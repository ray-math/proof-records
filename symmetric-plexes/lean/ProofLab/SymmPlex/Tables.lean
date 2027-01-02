import ProofLab.SymmPlex.Band
import ProofLab.SymmPlex.Extend

/-!
# The two certificates

The band consists of 3 plexes for `Z₂²` and of 5 plexes for `Z₂³`. Each numeral stores a table in
base 8. The tables were found with the solver CP-SAT. Here the kernel checks them from scratch.
-/

set_option linter.style.longLine false

namespace ProofLab.SymmPlex

open Finset

/-- `Z₂³`. -/
abbrev Q3 := ZMod 2 × ZMod 2 × ZMod 2

/-- Numbering of `Q3`. -/
def qi3 (u : Q3) : ℕ := u.1.val + 2 * u.2.1.val + 4 * u.2.2.val

/-- The base 8 digit with index `k`. -/
def dig (r : ℕ) [NeZero r] (N k : ℕ) : Fin r := Fin.ofNat r (N / 8 ^ k % 8)

/-- The certificate for `Z₂²`. -/
def cert2 : Cert Q 3 where
  g := fun u => (u.2, u.1 + u.2)
  g_bij := by decide
  g_cm := by decide
  D := fun s a b => dig 3 221733031289845936329938429113517738555737411282674569760468013395809417 (16 * s.val + 4 * qi a + qi b)
  B := fun s a => dig 3 306288773382537856 (4 * s.val + qi a)
  symm := by decide +kernel
  row := by decide +kernel
  sym := by decide +kernel

/-- The certificate for `Z₂³`. -/
def cert3 : Cert Q3 5 where
  g := fun u => (u.2.2, u.1 + u.2.2, u.2.1)
  g_bij := by decide
  g_cm := by decide
  D := fun s a b => dig 5 5352147024039689952223564026471233964279602432208580136152479645893660046249392052082994796080933198633871625137947885726229880534622118754485957113809802004515681903336988604935010852895563515215605911953375722373701819060657433557263556946894416755990639566122519793470275956359236781858 (64 * s.val + 8 * qi3 a + qi3 b)
  B := fun s a => dig 5 21272554321269449083208308724212233 (8 * s.val + qi3 a)
  symm := by decide +kernel
  row := by decide +kernel
  sym := by decide +kernel

theorem cm_Q : CM Q := ⟨cert2.g, cert2.g_bij, cert2.g_cm⟩
theorem cm_Q3 : CM Q3 := ⟨cert3.g, cert3.g_bij, cert3.g_cm⟩

end ProofLab.SymmPlex
