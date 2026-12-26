import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range343Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range343Table : List Erdos1011PriceWitness := [
  ⟨343, 1, 6, 6, 42⟩,
  ⟨343, 2, 6, 6, 42⟩,
  ⟨343, 4, 6, 4, 42⟩,
  ⟨343, 5, 6, 6, 68⟩,
  ⟨343, 16, 6, 2, 40⟩,
  ⟨343, 17, 6, 6, 66⟩,
  ⟨343, 18, 6, 6, 66⟩,
  ⟨343, 20, 6, 4, 66⟩,
  ⟨343, 21, 5, 6, 82⟩,
  ⟨343, 64, 6, 4, 42⟩,
  ⟨343, 66, 6, 6, 68⟩,
  ⟨343, 68, 6, 6, 66⟩,
  ⟨343, 80, 6, 4, 66⟩,
  ⟨343, 82, 5, 6, 82⟩,
  ⟨343, 84, 6, 6, 80⟩,
  ⟨343, 256, 6, 6, 42⟩,
  ⟨343, 257, 4, 8, 64⟩,
  ⟨343, 258, 4, 8, 64⟩,
  ⟨343, 260, 6, 6, 68⟩,
  ⟨343, 261, 4, 8, 76⟩,
  ⟨343, 272, 6, 6, 66⟩,
  ⟨343, 273, 4, 8, 76⟩,
  ⟨343, 274, 4, 8, 76⟩,
  ⟨343, 276, 4, 6, 82⟩,
  ⟨343, 277, 4, 8, 82⟩,
  ⟨343, 320, 6, 6, 68⟩,
  ⟨343, 322, 4, 8, 76⟩,
  ⟨343, 324, 4, 8, 80⟩,
  ⟨343, 336, 4, 6, 82⟩,
  ⟨343, 338, 4, 8, 82⟩,
  ⟨343, 340, 4, 8, 86⟩,
  ⟨344, 8, 8, 8, 34⟩,
  ⟨344, 16, 8, 6, 34⟩,
  ⟨344, 64, 8, 6, 32⟩,
  ⟨344, 72, 8, 8, 50⟩,
  ⟨344, 80, 8, 8, 50⟩,
  ⟨344, 256, 6, 8, 34⟩,
  ⟨344, 264, 6, 10, 46⟩,
  ⟨344, 272, 6, 8, 48⟩,
  ⟨344, 320, 6, 8, 48⟩,
  ⟨344, 328, 6, 10, 50⟩,
  ⟨344, 336, 6, 10, 52⟩,
  ⟨345, 1, 6, 6, 38⟩,
  ⟨345, 8, 6, 6, 38⟩,
  ⟨345, 9, 6, 8, 56⟩,
  ⟨345, 16, 6, 6, 38⟩,
  ⟨345, 17, 6, 6, 58⟩,
  ⟨345, 64, 6, 6, 38⟩,
  ⟨345, 72, 6, 6, 58⟩,
  ⟨345, 80, 6, 6, 60⟩,
  ⟨345, 256, 6, 8, 36⟩,
  ⟨345, 257, 6, 8, 56⟩,
  ⟨345, 264, 6, 8, 56⟩,
  ⟨345, 265, 4, 8, 62⟩,
  ⟨345, 272, 6, 8, 56⟩,
  ⟨345, 273, 4, 8, 66⟩,
  ⟨345, 320, 6, 8, 56⟩,
  ⟨345, 328, 4, 8, 66⟩,
  ⟨345, 336, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range343Keys : erdos1011PriceS9A5L7Range343Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range343Domain 343 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range343Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range343Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range343 {R J : Nat}
    (hR : 343 ≤ R ∧ R < 346) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range343Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range343Keys erdos1011PriceS9A5L7Range343Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range343
