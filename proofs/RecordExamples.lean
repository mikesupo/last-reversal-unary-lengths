/- Claude's executable examples from Mine05.lean. Separate from the 32 proof modules. -/
import ClaudeControls
namespace ClaudeFive
open Unary Unary.Source PrefixArithmetic DoubledOrdering
def cases : List (Option Record) := [
  none,
  some ⟨[4,5,6],15,1⟩,                  -- valid, YES
  some ⟨[4,5,6,4,5,6],15,2⟩,            -- valid, YES
  some ⟨[4,4,4,4,4,6,6,6,7],15,3⟩,      -- valid, NO
  some ⟨[5,5,6],16,1⟩,                  -- valid, YES
  some ⟨[4,5,6],0,1⟩,                   -- b = 0
  some ⟨[4,5,6],-15,1⟩,                 -- b < 0
  some ⟨[],15,0⟩,                       -- m = 0
  some ⟨[4,5,6],15,2⟩,                  -- wrong length
  some ⟨[4,5,6,4,5,6],15,1⟩,            -- wrong length
  some ⟨[4,5,7],15,1⟩,                  -- wrong total
  some ⟨[3,6,6],15,1⟩,                  -- item at most b/4
  some ⟨[4,6,6],16,1⟩,                  -- item equal to b/4
  some ⟨[10,6,6,6,6,6],20,2⟩,           -- item equal to b/2
  some ⟨[-1,8,8],15,1⟩,                 -- negative item
  some ⟨[0,7,8],15,1⟩ ]                 -- zero item

#eval cases.map wall
#eval cases.map free
#eval cases.map doubled
end ClaudeFive
