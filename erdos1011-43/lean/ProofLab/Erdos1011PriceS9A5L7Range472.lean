import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range472Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range472Table : List Erdos1011PriceWitness := [
  ⟨472, 8, 6, 6, 34⟩,
  ⟨472, 16, 6, 4, 34⟩,
  ⟨472, 64, 6, 4, 32⟩,
  ⟨472, 72, 6, 6, 52⟩,
  ⟨472, 80, 6, 6, 52⟩,
  ⟨472, 128, 6, 6, 34⟩,
  ⟨472, 136, 4, 8, 54⟩,
  ⟨472, 144, 6, 6, 54⟩,
  ⟨472, 192, 6, 6, 52⟩,
  ⟨472, 200, 4, 8, 62⟩,
  ⟨472, 208, 6, 8, 62⟩,
  ⟨472, 256, 6, 6, 34⟩,
  ⟨472, 264, 4, 8, 54⟩,
  ⟨472, 272, 6, 6, 54⟩,
  ⟨472, 320, 6, 6, 52⟩,
  ⟨472, 328, 4, 8, 62⟩,
  ⟨472, 336, 6, 8, 62⟩,
  ⟨472, 384, 4, 8, 48⟩,
  ⟨472, 392, 3, 8, 56⟩,
  ⟨472, 400, 4, 8, 56⟩,
  ⟨472, 448, 4, 8, 56⟩,
  ⟨472, 456, 2, 8, 58⟩,
  ⟨472, 464, 4, 8, 60⟩,
  ⟨473, 1, 4, 4, 36⟩,
  ⟨473, 8, 4, 4, 36⟩,
  ⟨473, 9, 4, 6, 52⟩,
  ⟨473, 16, 6, 4, 34⟩,
  ⟨473, 17, 4, 4, 54⟩,
  ⟨473, 64, 6, 4, 34⟩,
  ⟨473, 72, 4, 4, 54⟩,
  ⟨473, 80, 4, 4, 56⟩,
  ⟨473, 128, 4, 6, 34⟩,
  ⟨473, 129, 4, 6, 52⟩,
  ⟨473, 136, 4, 6, 52⟩,
  ⟨473, 137, 3, 7, 64⟩,
  ⟨473, 144, 4, 6, 52⟩,
  ⟨473, 145, 4, 6, 64⟩,
  ⟨473, 192, 4, 6, 52⟩,
  ⟨473, 200, 4, 6, 64⟩,
  ⟨473, 208, 4, 6, 66⟩,
  ⟨473, 256, 4, 6, 34⟩,
  ⟨473, 257, 4, 6, 52⟩,
  ⟨473, 264, 4, 6, 52⟩,
  ⟨473, 265, 3, 7, 64⟩,
  ⟨473, 272, 4, 6, 52⟩,
  ⟨473, 273, 4, 6, 64⟩,
  ⟨473, 320, 4, 6, 52⟩,
  ⟨473, 328, 4, 6, 64⟩,
  ⟨473, 336, 4, 6, 66⟩,
  ⟨473, 384, 4, 6, 52⟩,
  ⟨473, 385, 3, 8, 62⟩,
  ⟨473, 392, 3, 8, 62⟩,
  ⟨473, 393, 2, 8, 66⟩,
  ⟨473, 400, 3, 8, 63⟩,
  ⟨473, 401, 2, 8, 66⟩,
  ⟨473, 448, 3, 8, 63⟩,
  ⟨473, 456, 2, 8, 66⟩,
  ⟨473, 464, 2, 8, 70⟩]

theorem erdos1011PriceS9A5L7Range472Keys : erdos1011PriceS9A5L7Range472Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range472Domain 472 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range472Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range472Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range472 {R J : Nat}
    (hR : 472 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range472Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range472Keys erdos1011PriceS9A5L7Range472Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range472
