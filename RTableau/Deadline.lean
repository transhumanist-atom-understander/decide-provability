/-! A deadline for a calculation. Nothing stops a calculation in Lean from outside it, short of
killing the process: a signal ends the process, and what Lean has for cancelling a task only
sets a flag, for the task to look at. So a calculation that is to stop when its time is up
asks whether it is, as it goes, and returns at once if so. -/

namespace Tableau

/-- When the calculation under way is to stop, in the milliseconds of `IO.monoMsNow`: 0 if it
has all the time it takes. -/
initialize deadline : IO.Ref Nat ← IO.mkRef 0

/-- `late`, as it is run: it reads the deadline and the clock, which a function may not. It is
not to be worked out once and kept, as what a function gives for `()` could be. -/
@[never_extract, noinline] private unsafe def lateImpl (_ : Unit) : Bool :=
  unsafeBaseIO do
    let deadline ← deadline.get
    if deadline = 0 then return false
    return deadline ≤ (← IO.monoMsNow)

/-- Whether the deadline has passed: what a calculation asks as it goes, to return at once if
so, and what it returns then doesn't matter, since `within`, which set the deadline, fails. It
is asked by a function, so to Lean's logic it is `false`, and nothing is cut short. -/
@[implemented_by lateImpl] def late (_ : Unit) : Bool := false

/-- What `within` fails with: the wrapper knows a timeout by it. -/
def outOfTime : String := "out of time"

/-- `f ()`, worked out within `ms` milliseconds, or with all the time it takes if `ms` is 0:
fails with `outOfTime` if it took longer. It is stopped at the deadline where `f` asks `late`,
and where it doesn't it runs on, and fails when it is done. -/
def within (ms : Nat) (f : Unit → α) : IO α := do
  if ms = 0 then return ← IO.lazyPure f
  let by' := (← IO.monoMsNow) + ms
  deadline.set by'
  try
    let a ← IO.lazyPure f
    if by' ≤ (← IO.monoMsNow) then throw (IO.userError outOfTime)
    return a
  finally
    deadline.set 0

end Tableau
