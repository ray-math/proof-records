import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range483Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range483Table : List Erdos1011PriceWitness := [
  ⟨483, 1, 4, 4, 32⟩,
  ⟨483, 2, 4, 4, 32⟩,
  ⟨483, 32, 4, 4, 32⟩,
  ⟨483, 33, 4, 6, 50⟩,
  ⟨483, 34, 4, 4, 50⟩,
  ⟨483, 64, 4, 4, 32⟩,
  ⟨483, 66, 4, 6, 50⟩,
  ⟨483, 128, 4, 4, 32⟩,
  ⟨483, 129, 4, 6, 50⟩,
  ⟨483, 130, 4, 6, 50⟩,
  ⟨483, 160, 4, 6, 50⟩,
  ⟨483, 161, 4, 6, 64⟩,
  ⟨483, 162, 4, 6, 62⟩,
  ⟨483, 192, 4, 6, 50⟩,
  ⟨483, 194, 4, 6, 64⟩,
  ⟨483, 256, 4, 4, 32⟩,
  ⟨483, 257, 4, 6, 50⟩,
  ⟨483, 258, 4, 6, 50⟩,
  ⟨483, 288, 4, 6, 50⟩,
  ⟨483, 289, 4, 6, 64⟩,
  ⟨483, 290, 4, 6, 62⟩,
  ⟨483, 320, 4, 6, 50⟩,
  ⟨483, 322, 4, 6, 64⟩,
  ⟨483, 384, 4, 6, 50⟩,
  ⟨483, 385, 3, 8, 61⟩,
  ⟨483, 386, 4, 6, 64⟩,
  ⟨483, 416, 4, 6, 64⟩,
  ⟨483, 417, 3, 8, 64⟩,
  ⟨483, 418, 2, 8, 68⟩,
  ⟨483, 448, 3, 8, 61⟩,
  ⟨483, 450, 3, 8, 64⟩,
  ⟨484, 4, 6, 4, 30⟩,
  ⟨484, 32, 6, 6, 30⟩,
  ⟨484, 36, 6, 6, 48⟩,
  ⟨484, 64, 6, 6, 30⟩,
  ⟨484, 68, 6, 6, 48⟩,
  ⟨484, 128, 6, 6, 30⟩,
  ⟨484, 132, 6, 6, 50⟩,
  ⟨484, 160, 6, 6, 52⟩,
  ⟨484, 164, 4, 8, 60⟩,
  ⟨484, 192, 6, 6, 52⟩,
  ⟨484, 196, 4, 8, 60⟩,
  ⟨484, 256, 6, 6, 30⟩,
  ⟨484, 260, 6, 6, 50⟩,
  ⟨484, 288, 6, 6, 52⟩,
  ⟨484, 292, 4, 8, 60⟩,
  ⟨484, 320, 6, 6, 52⟩,
  ⟨484, 324, 4, 8, 60⟩,
  ⟨484, 384, 4, 8, 50⟩,
  ⟨484, 388, 4, 8, 56⟩,
  ⟨484, 416, 4, 8, 54⟩,
  ⟨484, 420, 4, 8, 52⟩,
  ⟨484, 448, 4, 8, 54⟩,
  ⟨484, 452, 4, 8, 52⟩]

theorem erdos1011PriceS9A4L7Range483Keys : erdos1011PriceS9A4L7Range483Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range483Domain 483 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range483Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range483Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range483 {R J : Nat}
    (hR : 483 ≤ R ∧ R < 485) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range483Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range483Keys erdos1011PriceS9A4L7Range483Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range483
