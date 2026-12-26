import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range453Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 6, 4, 34⟩,
  ⟨453, 4, 6, 4, 32⟩,
  ⟨453, 5, 6, 6, 52⟩,
  ⟨453, 64, 6, 6, 34⟩,
  ⟨453, 68, 6, 6, 52⟩,
  ⟨453, 128, 6, 6, 34⟩,
  ⟨453, 129, 6, 6, 54⟩,
  ⟨453, 132, 6, 6, 52⟩,
  ⟨453, 133, 6, 8, 62⟩,
  ⟨453, 192, 4, 8, 54⟩,
  ⟨453, 196, 4, 8, 62⟩,
  ⟨453, 256, 6, 6, 34⟩,
  ⟨453, 257, 6, 6, 54⟩,
  ⟨453, 260, 6, 6, 52⟩,
  ⟨453, 261, 6, 8, 62⟩,
  ⟨453, 320, 4, 8, 54⟩,
  ⟨453, 324, 4, 8, 62⟩,
  ⟨453, 384, 4, 8, 46⟩,
  ⟨453, 385, 4, 8, 52⟩,
  ⟨453, 388, 4, 8, 54⟩,
  ⟨453, 389, 4, 8, 52⟩,
  ⟨453, 448, 3, 8, 50⟩,
  ⟨453, 452, 2, 8, 50⟩,
  ⟨454, 2, 6, 4, 34⟩,
  ⟨454, 4, 6, 6, 34⟩,
  ⟨454, 64, 6, 4, 32⟩,
  ⟨454, 66, 6, 6, 52⟩,
  ⟨454, 68, 6, 6, 52⟩,
  ⟨454, 128, 6, 6, 34⟩,
  ⟨454, 130, 6, 6, 54⟩,
  ⟨454, 132, 4, 8, 54⟩,
  ⟨454, 192, 6, 6, 52⟩,
  ⟨454, 194, 6, 8, 62⟩,
  ⟨454, 196, 4, 8, 62⟩,
  ⟨454, 256, 6, 6, 34⟩,
  ⟨454, 258, 6, 6, 54⟩,
  ⟨454, 260, 4, 8, 54⟩,
  ⟨454, 320, 6, 6, 52⟩,
  ⟨454, 322, 6, 8, 62⟩,
  ⟨454, 324, 4, 8, 62⟩,
  ⟨454, 384, 4, 8, 46⟩,
  ⟨454, 386, 4, 8, 52⟩,
  ⟨454, 388, 3, 8, 50⟩,
  ⟨454, 448, 4, 8, 54⟩,
  ⟨454, 450, 4, 8, 52⟩,
  ⟨454, 452, 2, 8, 50⟩,
  ⟨455, 1, 4, 4, 32⟩,
  ⟨455, 2, 4, 4, 32⟩,
  ⟨455, 4, 4, 4, 32⟩,
  ⟨455, 5, 4, 6, 50⟩,
  ⟨455, 64, 4, 4, 32⟩,
  ⟨455, 66, 4, 6, 50⟩,
  ⟨455, 68, 4, 4, 50⟩,
  ⟨455, 128, 4, 4, 32⟩,
  ⟨455, 129, 4, 6, 50⟩,
  ⟨455, 130, 4, 6, 50⟩,
  ⟨455, 132, 4, 6, 50⟩,
  ⟨455, 133, 4, 6, 64⟩,
  ⟨455, 192, 4, 6, 50⟩,
  ⟨455, 194, 4, 6, 64⟩,
  ⟨455, 196, 4, 6, 62⟩,
  ⟨455, 256, 4, 4, 32⟩,
  ⟨455, 257, 4, 6, 50⟩,
  ⟨455, 258, 4, 6, 50⟩,
  ⟨455, 260, 4, 6, 50⟩,
  ⟨455, 261, 4, 6, 64⟩,
  ⟨455, 320, 4, 6, 50⟩,
  ⟨455, 322, 4, 6, 64⟩,
  ⟨455, 324, 4, 6, 62⟩,
  ⟨455, 384, 4, 6, 50⟩,
  ⟨455, 385, 3, 8, 61⟩,
  ⟨455, 386, 3, 8, 61⟩,
  ⟨455, 388, 4, 6, 64⟩,
  ⟨455, 389, 3, 8, 64⟩,
  ⟨455, 448, 4, 6, 64⟩,
  ⟨455, 450, 3, 8, 64⟩,
  ⟨455, 452, 2, 8, 68⟩]

theorem erdos1011PriceS9A4L7Range453Keys : erdos1011PriceS9A4L7Range453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range453Domain 453 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range453Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 456) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range453Keys erdos1011PriceS9A4L7Range453Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range453
