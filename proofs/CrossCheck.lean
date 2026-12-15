/-
Executable comparison only. No part of the proof imports this file.
Input lines contain the source target followed by all source items.
-/
import AuxSize
open Unary

def readSource (b : Int) (xs : List Int) : Option Instance :=
  let m := xs.length/3
  if h : 0 < b ∧ 0 < m ∧ xs.length = 3*m ∧ xs.sum = (m:Int)*b ∧
     ∀ x ∈ xs, b < 4*x ∧ 2*x < b then
    some ⟨xs,b,m,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Supply the path to the numeric inputs")
  let text ← IO.FS.readFile file
  for line in text.splitOn "\n" do
    if line.trim != "" then
      let some (b::xs) := (line.trim.splitOn " ").mapM String.toInt? |
        throw (IO.userError "invalid input")
      let some u := readSource b xs | throw (IO.userError "invalid promise")
      let p := u.padded
      let d := u.rowData
      let vals : List Int := [p.m,p.b,p.M,p.B,d.n,d.D,d.H,d.X,Instance.capMarks u.m u.b]
      IO.println s!"{vals}|{p.items}|{p.A}|{u.doubledOutput}"
