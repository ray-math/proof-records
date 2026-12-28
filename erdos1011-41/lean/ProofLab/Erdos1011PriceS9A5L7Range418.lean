import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range418Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range418Table : List Erdos1011PriceWitness := [
  ⟨418, 2, 8, 6, 30⟩,
  ⟨418, 32, 8, 6, 30⟩,
  ⟨418, 34, 6, 6, 44⟩,
  ⟨418, 128, 6, 8, 30⟩,
  ⟨418, 130, 6, 8, 44⟩,
  ⟨418, 160, 6, 8, 44⟩,
  ⟨418, 162, 6, 8, 46⟩,
  ⟨418, 256, 6, 8, 30⟩,
  ⟨418, 258, 6, 8, 44⟩,
  ⟨418, 288, 6, 8, 44⟩,
  ⟨418, 290, 6, 8, 46⟩,
  ⟨418, 384, 4, 8, 44⟩,
  ⟨418, 386, 4, 10, 46⟩,
  ⟨418, 416, 4, 10, 46⟩,
  ⟨418, 418, 0, 10, 40⟩,
  ⟨419, 1, 6, 4, 34⟩,
  ⟨419, 2, 6, 6, 34⟩,
  ⟨419, 32, 6, 4, 32⟩,
  ⟨419, 33, 6, 6, 52⟩,
  ⟨419, 34, 6, 6, 52⟩,
  ⟨419, 128, 6, 6, 34⟩,
  ⟨419, 129, 6, 6, 54⟩,
  ⟨419, 130, 4, 8, 54⟩,
  ⟨419, 160, 6, 6, 52⟩,
  ⟨419, 161, 6, 8, 62⟩,
  ⟨419, 162, 4, 8, 62⟩,
  ⟨419, 256, 6, 6, 34⟩,
  ⟨419, 257, 6, 6, 54⟩,
  ⟨419, 258, 4, 8, 54⟩,
  ⟨419, 288, 6, 6, 52⟩,
  ⟨419, 289, 6, 8, 62⟩,
  ⟨419, 290, 4, 8, 62⟩,
  ⟨419, 384, 4, 8, 48⟩,
  ⟨419, 385, 4, 8, 56⟩,
  ⟨419, 386, 3, 8, 56⟩,
  ⟨419, 416, 4, 8, 56⟩,
  ⟨419, 417, 4, 8, 60⟩,
  ⟨419, 418, 2, 8, 58⟩,
  ⟨420, 4, 8, 6, 30⟩,
  ⟨420, 32, 8, 6, 30⟩,
  ⟨420, 36, 6, 6, 44⟩,
  ⟨420, 128, 6, 8, 30⟩,
  ⟨420, 132, 6, 8, 44⟩,
  ⟨420, 160, 6, 8, 44⟩,
  ⟨420, 164, 6, 8, 46⟩,
  ⟨420, 256, 6, 8, 30⟩,
  ⟨420, 260, 6, 8, 44⟩,
  ⟨420, 288, 6, 8, 44⟩,
  ⟨420, 292, 6, 8, 46⟩,
  ⟨420, 384, 4, 8, 44⟩,
  ⟨420, 388, 4, 10, 46⟩,
  ⟨420, 416, 4, 10, 46⟩,
  ⟨420, 420, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range418Keys : erdos1011PriceS9A5L7Range418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range418Domain 418 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range418Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 421) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range418Keys erdos1011PriceS9A5L7Range418Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range418
