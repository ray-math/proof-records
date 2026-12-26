import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range46Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 10, 8, 40⟩,
  ⟨46, 4, 10, 10, 40⟩,
  ⟨46, 8, 10, 8, 40⟩,
  ⟨46, 10, 8, 10, 60⟩,
  ⟨46, 32, 10, 10, 40⟩,
  ⟨46, 34, 8, 10, 58⟩,
  ⟨46, 36, 8, 10, 56⟩,
  ⟨46, 40, 8, 10, 58⟩,
  ⟨46, 42, 8, 10, 58⟩,
  ⟨47, 1, 8, 6, 46⟩,
  ⟨47, 2, 8, 8, 46⟩,
  ⟨47, 4, 8, 8, 46⟩,
  ⟨47, 5, 8, 8, 72⟩,
  ⟨47, 8, 8, 6, 46⟩,
  ⟨47, 9, 8, 8, 72⟩,
  ⟨47, 10, 8, 8, 72⟩,
  ⟨47, 32, 8, 8, 46⟩,
  ⟨47, 33, 8, 8, 72⟩,
  ⟨47, 34, 8, 10, 70⟩,
  ⟨47, 36, 8, 10, 70⟩,
  ⟨47, 37, 6, 10, 80⟩,
  ⟨47, 40, 8, 8, 72⟩,
  ⟨47, 41, 8, 10, 82⟩,
  ⟨47, 42, 6, 10, 80⟩,
  ⟨48, 16, 10, 10, 20⟩,
  ⟨48, 32, 10, 10, 20⟩,
  ⟨48, 48, 0, 10, 20⟩,
  ⟨49, 1, 10, 10, 30⟩,
  ⟨49, 16, 10, 10, 30⟩,
  ⟨49, 32, 10, 10, 30⟩,
  ⟨49, 33, 8, 10, 40⟩,
  ⟨49, 48, 8, 10, 40⟩,
  ⟨50, 2, 10, 8, 30⟩,
  ⟨50, 16, 10, 8, 30⟩,
  ⟨50, 18, 10, 10, 40⟩,
  ⟨50, 32, 8, 10, 30⟩,
  ⟨50, 34, 8, 10, 38⟩,
  ⟨50, 48, 8, 10, 38⟩,
  ⟨50, 50, 0, 10, 30⟩,
  ⟨51, 1, 10, 10, 40⟩,
  ⟨51, 2, 10, 8, 40⟩,
  ⟨51, 16, 10, 8, 40⟩,
  ⟨51, 18, 8, 10, 60⟩,
  ⟨51, 32, 10, 10, 40⟩,
  ⟨51, 33, 8, 10, 56⟩,
  ⟨51, 34, 8, 10, 58⟩,
  ⟨51, 48, 8, 10, 58⟩,
  ⟨51, 50, 8, 10, 58⟩,
  ⟨52, 4, 10, 8, 30⟩,
  ⟨52, 16, 10, 8, 30⟩,
  ⟨52, 20, 10, 10, 40⟩,
  ⟨52, 32, 8, 10, 30⟩,
  ⟨52, 36, 8, 10, 38⟩,
  ⟨52, 48, 8, 10, 38⟩,
  ⟨52, 52, 0, 10, 30⟩,
  ⟨53, 1, 10, 8, 40⟩,
  ⟨53, 4, 10, 6, 38⟩,
  ⟨53, 5, 10, 8, 60⟩,
  ⟨53, 16, 10, 8, 40⟩,
  ⟨53, 20, 10, 8, 60⟩,
  ⟨53, 32, 8, 10, 38⟩,
  ⟨53, 33, 8, 10, 54⟩,
  ⟨53, 36, 8, 10, 56⟩,
  ⟨53, 37, 8, 10, 56⟩,
  ⟨53, 48, 8, 10, 54⟩,
  ⟨53, 52, 8, 10, 56⟩,
  ⟨54, 2, 10, 8, 40⟩,
  ⟨54, 4, 10, 8, 40⟩,
  ⟨54, 16, 10, 6, 38⟩,
  ⟨54, 18, 10, 8, 60⟩,
  ⟨54, 20, 10, 8, 60⟩,
  ⟨54, 32, 8, 10, 38⟩,
  ⟨54, 34, 8, 10, 54⟩,
  ⟨54, 36, 8, 10, 54⟩,
  ⟨54, 48, 8, 10, 56⟩,
  ⟨54, 50, 8, 10, 56⟩,
  ⟨54, 52, 8, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range46Keys : erdos1011PriceS9A5L5Range46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range46Domain 46 9 := by decide +kernel

theorem erdos1011PriceS9A5L5Range46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range46Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range46Keys erdos1011PriceS9A5L5Range46Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range46
