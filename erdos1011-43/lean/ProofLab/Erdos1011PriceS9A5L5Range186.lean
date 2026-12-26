import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range186Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 8, 4, 42⟩,
  ⟨186, 8, 8, 6, 44⟩,
  ⟨186, 10, 8, 6, 68⟩,
  ⟨186, 16, 8, 6, 44⟩,
  ⟨186, 18, 8, 6, 68⟩,
  ⟨186, 32, 8, 8, 44⟩,
  ⟨186, 34, 8, 8, 68⟩,
  ⟨186, 40, 6, 8, 70⟩,
  ⟨186, 42, 6, 8, 80⟩,
  ⟨186, 48, 6, 8, 70⟩,
  ⟨186, 50, 6, 8, 80⟩,
  ⟨186, 128, 8, 8, 44⟩,
  ⟨186, 130, 8, 8, 68⟩,
  ⟨186, 136, 6, 8, 70⟩,
  ⟨186, 138, 6, 8, 80⟩,
  ⟨186, 144, 6, 8, 70⟩,
  ⟨186, 146, 6, 8, 80⟩,
  ⟨186, 160, 6, 10, 60⟩,
  ⟨186, 162, 6, 10, 70⟩,
  ⟨186, 168, 4, 10, 66⟩,
  ⟨186, 170, 4, 10, 66⟩,
  ⟨186, 176, 4, 10, 66⟩,
  ⟨186, 178, 4, 10, 66⟩,
  ⟨187, 1, 6, 6, 44⟩,
  ⟨187, 2, 6, 4, 44⟩,
  ⟨187, 8, 6, 4, 44⟩,
  ⟨187, 9, 6, 6, 70⟩,
  ⟨187, 10, 6, 6, 70⟩,
  ⟨187, 16, 6, 6, 44⟩,
  ⟨187, 18, 6, 6, 70⟩,
  ⟨187, 32, 6, 6, 44⟩,
  ⟨187, 33, 6, 8, 70⟩,
  ⟨187, 34, 6, 6, 70⟩,
  ⟨187, 40, 6, 6, 70⟩,
  ⟨187, 41, 5, 8, 86⟩,
  ⟨187, 42, 6, 8, 86⟩,
  ⟨187, 48, 6, 8, 70⟩,
  ⟨187, 50, 5, 8, 86⟩,
  ⟨187, 128, 6, 6, 44⟩,
  ⟨187, 129, 6, 8, 70⟩,
  ⟨187, 130, 6, 6, 70⟩,
  ⟨187, 136, 6, 6, 70⟩,
  ⟨187, 137, 5, 8, 86⟩,
  ⟨187, 138, 6, 8, 86⟩,
  ⟨187, 144, 6, 8, 70⟩,
  ⟨187, 146, 5, 8, 86⟩,
  ⟨187, 160, 6, 8, 70⟩,
  ⟨187, 161, 4, 10, 80⟩,
  ⟨187, 162, 4, 8, 86⟩,
  ⟨187, 168, 4, 8, 86⟩,
  ⟨187, 169, 4, 10, 84⟩,
  ⟨187, 170, 4, 10, 92⟩,
  ⟨187, 176, 4, 10, 80⟩,
  ⟨187, 178, 4, 10, 84⟩,
  ⟨188, 4, 8, 6, 40⟩,
  ⟨188, 8, 8, 8, 40⟩,
  ⟨188, 16, 8, 6, 40⟩,
  ⟨188, 20, 6, 8, 64⟩,
  ⟨188, 32, 8, 8, 40⟩,
  ⟨188, 36, 6, 8, 64⟩,
  ⟨188, 40, 6, 8, 64⟩,
  ⟨188, 48, 6, 8, 64⟩,
  ⟨188, 52, 6, 8, 74⟩,
  ⟨188, 128, 8, 8, 40⟩,
  ⟨188, 132, 6, 8, 64⟩,
  ⟨188, 136, 6, 8, 64⟩,
  ⟨188, 144, 6, 8, 64⟩,
  ⟨188, 148, 6, 8, 74⟩,
  ⟨188, 160, 6, 8, 64⟩,
  ⟨188, 164, 6, 10, 72⟩,
  ⟨188, 168, 6, 10, 70⟩,
  ⟨188, 176, 6, 10, 72⟩,
  ⟨188, 180, 6, 10, 68⟩]

theorem erdos1011PriceS9A5L5Range186Keys : erdos1011PriceS9A5L5Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range186Domain 186 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range186Keys erdos1011PriceS9A5L5Range186Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range186
