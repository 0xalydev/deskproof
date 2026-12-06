/-
  deskproof-model — replays event sequences through the Lean model (compiled) and prints one
  state line per event, for the differential test (diff/run.mjs).

  Input (stdin), one sequence per block:
    seq <plan 0-3> <size> <fee> <start> <mark> <half> <takerPpm> <fundPpm> <lev>
    holder <size-ignored> <tokens> <usdCents> <start> <mark> <half> <takerPpm> <fundPpm> <lev>
    t <q> | c | p <mark> | d | w | h <tokens> <usdCents>
    end
  Money in micro-USD, tokens in micro-tokens, holding value in cents.

  Output: one line per state (after creation and after every event):
    <ok> <status> <phase> <id> <balance> <dayOpen> <dayFlow> <szi> <daily> <total> <reserve>
    <payouts> <paidOut> <gross> <trader> <firm> <reserved> <holdShort>
  where daily / total are the floors in units of $0.00000001 and the payout columns describe the
  most recent request (-1 when there is none). `none` when a holder claim is refused.
-/
import DeskProof
open DeskProof

def statusCode : Status → Nat
  | .active => 0 | .breached => 1 | .passed => 2 | .closed => 3

def phaseCode : Phase → Nat
  | .eval => 0 | .funded => 1

def render (s : Sys) (ok : Bool) : String :=
  let d := s.cur
  let (g, t, f, r) := match s.last with
    | some po => (po.gross, po.trader, po.firm, po.reserved)
    | none => (-1, -1, -1, -1)
  let cols : List String :=
    [ toString (if ok then 1 else 0), toString (statusCode d.status), toString (phaseCode d.phase),
      toString d.id, toString d.balance, toString d.dayOpen, toString d.dayFlow, toString d.szi,
      toString (d.dailyX / 100), toString (d.totalX / 100), toString s.reserve,
      toString d.payouts, toString d.paidOut, toString g, toString t, toString f, toString r,
      toString (if d.holdShort then 1 else 0) ]
  " ".intercalate cols

def ints (ws : List String) : List Int := ws.filterMap String.toInt?

def parseEv (ws : List String) : Option Ev :=
  match ws with
  | ["t", q] => q.toInt?.map Ev.trade
  | ["c"] => some .close
  | ["p", m] => m.toInt?.map Ev.price
  | ["d"] => some .day
  | ["w"] => some .payout
  | ["h", t, u] => do pure (Ev.hold (← t.toInt?) (← u.toInt?))
  | _ => none

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (cur : Option Sys) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let ws := (((line.replace "\r" "").replace "\n" "").splitOn " ").filter (· ≠ "")
  match ws with
  | "seq" :: rest =>
    match ints rest with
    | [plan, size, fee, start, mark, half, taker, fund, lev] =>
      let m : Mkt := ⟨mark, half, taker, fund, lev⟩
      let s := Sys.buy (Plan.ofKey plan.toNat) size fee start m
      stdout.putStrLn (render s true)
      loop stdin stdout (some s)
    | _ => throw (IO.userError s!"bad seq line: {line}")
  | "holder" :: rest =>
    match ints rest with
    | [_, tokens, usd, start, mark, half, taker, fund, lev] =>
      let m : Mkt := ⟨mark, half, taker, fund, lev⟩
      match Sys.claimHolder tokens usd start m with
      | some s => stdout.putStrLn (render s true); loop stdin stdout (some s)
      | none => stdout.putStrLn "none"; loop stdin stdout none
    | _ => throw (IO.userError s!"bad holder line: {line}")
  | ["end"] => loop stdin stdout none
  | _ =>
    match cur, parseEv ws with
    | some s, some e =>
      let (s1, ok) := s.apply e
      let s' := s1.pay.tick
      stdout.putStrLn (render s' ok)
      loop stdin stdout (some s')
    | none, some _ => loop stdin stdout none
    | _, none => throw (IO.userError s!"bad event line: {line}")

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) none
