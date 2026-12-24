import Mathlib
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReach

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.FloorReachB`
-/

namespace CollatzConjecture.FloorReachB

open CollatzConjecture.FloorReach

set_option maxRecDepth 100000 in
theorem c11 : allR 200 6601 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c12 : allR 200 7201 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c13 : allR 200 7801 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c14 : allR 200 8401 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c15 : allR 200 9001 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c16 : allR 200 9601 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c17 : allR 200 10201 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c18 : allR 200 10801 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19 : allR 200 11401 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c20 : allR 200 12001 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c21 : allR 200 12601 600 = true := by decide +kernel

end CollatzConjecture.FloorReachB
