import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range246Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range246Table : List Erdos1011PriceWitness := [
  ⟨246, 2, 6, 4, 42⟩,
  ⟨246, 4, 6, 4, 42⟩,
  ⟨246, 16, 6, 2, 40⟩,
  ⟨246, 18, 6, 4, 66⟩,
  ⟨246, 20, 6, 4, 66⟩,
  ⟨246, 32, 6, 6, 42⟩,
  ⟨246, 34, 6, 6, 68⟩,
  ⟨246, 36, 6, 6, 68⟩,
  ⟨246, 48, 6, 6, 66⟩,
  ⟨246, 50, 5, 6, 82⟩,
  ⟨246, 52, 5, 6, 82⟩,
  ⟨246, 64, 6, 6, 42⟩,
  ⟨246, 66, 6, 6, 68⟩,
  ⟨246, 68, 6, 6, 68⟩,
  ⟨246, 80, 6, 6, 66⟩,
  ⟨246, 82, 5, 6, 82⟩,
  ⟨246, 84, 5, 6, 82⟩,
  ⟨246, 96, 4, 8, 64⟩,
  ⟨246, 98, 4, 8, 76⟩,
  ⟨246, 100, 4, 8, 76⟩,
  ⟨246, 112, 4, 8, 76⟩,
  ⟨246, 114, 4, 8, 82⟩,
  ⟨246, 116, 4, 8, 82⟩,
  ⟨246, 128, 6, 6, 42⟩,
  ⟨246, 130, 6, 6, 68⟩,
  ⟨246, 132, 6, 6, 68⟩,
  ⟨246, 144, 6, 6, 66⟩,
  ⟨246, 146, 5, 6, 82⟩,
  ⟨246, 148, 5, 6, 82⟩,
  ⟨246, 160, 4, 8, 64⟩,
  ⟨246, 162, 4, 8, 76⟩,
  ⟨246, 164, 4, 8, 76⟩,
  ⟨246, 176, 4, 8, 76⟩,
  ⟨246, 178, 4, 8, 82⟩,
  ⟨246, 180, 4, 8, 82⟩,
  ⟨246, 192, 4, 8, 64⟩,
  ⟨246, 194, 4, 8, 76⟩,
  ⟨246, 196, 4, 8, 76⟩,
  ⟨246, 208, 4, 8, 76⟩,
  ⟨246, 210, 4, 8, 82⟩,
  ⟨246, 212, 4, 8, 82⟩,
  ⟨246, 224, 3, 10, 68⟩,
  ⟨246, 226, 2, 10, 68⟩,
  ⟨246, 228, 2, 10, 68⟩,
  ⟨246, 240, 0, 10, 72⟩,
  ⟨246, 242, 0, 10, 66⟩,
  ⟨246, 244, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range246Keys : erdos1011PriceS9A5L5Range246Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range246Domain 246 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range246Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range246Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range246 {R J : Nat}
    (hR : 246 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range246Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range246Keys erdos1011PriceS9A5L5Range246Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range246
