import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range429Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 6, 2, 38⟩,
  ⟨429, 4, 6, 4, 40⟩,
  ⟨429, 5, 6, 4, 64⟩,
  ⟨429, 8, 6, 4, 40⟩,
  ⟨429, 9, 6, 4, 62⟩,
  ⟨429, 32, 6, 2, 38⟩,
  ⟨429, 33, 6, 4, 60⟩,
  ⟨429, 36, 6, 4, 62⟩,
  ⟨429, 37, 5, 4, 76⟩,
  ⟨429, 40, 6, 4, 64⟩,
  ⟨429, 41, 5, 4, 76⟩,
  ⟨429, 128, 6, 6, 40⟩,
  ⟨429, 129, 4, 6, 60⟩,
  ⟨429, 132, 4, 6, 60⟩,
  ⟨429, 133, 4, 6, 72⟩,
  ⟨429, 136, 4, 6, 60⟩,
  ⟨429, 137, 4, 6, 70⟩,
  ⟨429, 160, 4, 6, 60⟩,
  ⟨429, 161, 4, 6, 70⟩,
  ⟨429, 164, 4, 6, 70⟩,
  ⟨429, 165, 4, 6, 76⟩,
  ⟨429, 168, 4, 6, 72⟩,
  ⟨429, 169, 4, 6, 76⟩,
  ⟨429, 256, 6, 6, 40⟩,
  ⟨429, 257, 4, 6, 60⟩,
  ⟨429, 260, 4, 6, 60⟩,
  ⟨429, 261, 4, 6, 72⟩,
  ⟨429, 264, 4, 6, 60⟩,
  ⟨429, 265, 4, 6, 70⟩,
  ⟨429, 288, 4, 6, 60⟩,
  ⟨429, 289, 4, 6, 70⟩,
  ⟨429, 292, 4, 6, 70⟩,
  ⟨429, 293, 4, 6, 76⟩,
  ⟨429, 296, 4, 6, 72⟩,
  ⟨429, 297, 4, 6, 76⟩,
  ⟨429, 384, 3, 8, 54⟩,
  ⟨429, 385, 2, 8, 64⟩,
  ⟨429, 388, 2, 8, 60⟩,
  ⟨429, 389, 2, 8, 66⟩,
  ⟨429, 392, 2, 8, 60⟩,
  ⟨429, 393, 2, 8, 62⟩,
  ⟨429, 416, 2, 8, 64⟩,
  ⟨429, 417, 2, 8, 66⟩,
  ⟨429, 420, 2, 8, 62⟩,
  ⟨429, 421, 0, 10, 66⟩,
  ⟨429, 424, 2, 8, 66⟩,
  ⟨429, 425, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range429Keys : erdos1011PriceS9A5L7Range429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range429Domain 429 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range429Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range429Keys erdos1011PriceS9A5L7Range429Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range429
