import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range44Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 8, 10, 28⟩,
  ⟨44, 8, 8, 8, 30⟩,
  ⟨44, 32, 10, 8, 28⟩,
  ⟨44, 36, 8, 10, 38⟩,
  ⟨44, 40, 8, 10, 40⟩,
  ⟨45, 1, 8, 6, 36⟩,
  ⟨45, 4, 8, 8, 36⟩,
  ⟨45, 5, 8, 8, 54⟩,
  ⟨45, 8, 8, 8, 36⟩,
  ⟨45, 9, 8, 8, 52⟩,
  ⟨45, 32, 8, 6, 36⟩,
  ⟨45, 33, 8, 8, 52⟩,
  ⟨45, 36, 8, 8, 52⟩,
  ⟨45, 37, 8, 8, 56⟩,
  ⟨45, 40, 8, 8, 54⟩,
  ⟨45, 41, 8, 8, 56⟩,
  ⟨46, 2, 8, 8, 38⟩,
  ⟨46, 4, 8, 10, 36⟩,
  ⟨46, 8, 8, 8, 38⟩,
  ⟨46, 10, 8, 8, 56⟩,
  ⟨46, 32, 8, 6, 38⟩,
  ⟨46, 34, 8, 8, 54⟩,
  ⟨46, 36, 8, 10, 54⟩,
  ⟨46, 40, 8, 8, 56⟩,
  ⟨46, 42, 8, 10, 58⟩,
  ⟨47, 1, 8, 6, 44⟩,
  ⟨47, 2, 8, 8, 44⟩,
  ⟨47, 4, 8, 8, 44⟩,
  ⟨47, 5, 6, 8, 70⟩,
  ⟨47, 8, 8, 6, 44⟩,
  ⟨47, 9, 8, 8, 68⟩,
  ⟨47, 10, 6, 8, 70⟩,
  ⟨47, 32, 8, 4, 42⟩,
  ⟨47, 33, 8, 6, 68⟩,
  ⟨47, 34, 8, 8, 68⟩,
  ⟨47, 36, 8, 8, 68⟩,
  ⟨47, 37, 6, 8, 80⟩,
  ⟨47, 40, 8, 6, 68⟩,
  ⟨47, 41, 8, 8, 78⟩,
  ⟨47, 42, 6, 8, 80⟩,
  ⟨48, 16, 10, 10, 20⟩,
  ⟨48, 32, 10, 10, 20⟩,
  ⟨49, 1, 10, 8, 28⟩,
  ⟨49, 16, 8, 10, 28⟩,
  ⟨49, 17, 8, 10, 38⟩,
  ⟨49, 32, 8, 8, 30⟩,
  ⟨49, 33, 8, 10, 40⟩,
  ⟨50, 2, 10, 8, 30⟩,
  ⟨50, 16, 10, 10, 30⟩,
  ⟨50, 18, 8, 10, 40⟩,
  ⟨50, 32, 10, 10, 30⟩,
  ⟨50, 34, 8, 10, 40⟩,
  ⟨51, 1, 8, 8, 36⟩,
  ⟨51, 2, 8, 8, 36⟩,
  ⟨51, 16, 8, 8, 36⟩,
  ⟨51, 17, 8, 8, 54⟩,
  ⟨51, 18, 6, 10, 52⟩,
  ⟨51, 32, 8, 8, 36⟩,
  ⟨51, 33, 8, 8, 56⟩,
  ⟨51, 34, 8, 8, 54⟩,
  ⟨52, 4, 10, 8, 28⟩,
  ⟨52, 16, 8, 8, 30⟩,
  ⟨52, 20, 8, 10, 40⟩,
  ⟨52, 32, 8, 10, 28⟩,
  ⟨52, 36, 8, 10, 38⟩,
  ⟨53, 1, 8, 6, 36⟩,
  ⟨53, 4, 8, 6, 36⟩,
  ⟨53, 5, 8, 8, 52⟩,
  ⟨53, 16, 8, 8, 36⟩,
  ⟨53, 17, 8, 8, 52⟩,
  ⟨53, 20, 8, 8, 54⟩,
  ⟨53, 21, 8, 8, 56⟩,
  ⟨53, 32, 8, 8, 36⟩,
  ⟨53, 33, 8, 8, 54⟩,
  ⟨53, 36, 8, 8, 52⟩,
  ⟨53, 37, 8, 8, 56⟩]

theorem erdos1011PriceS9A5L7Range44Keys : erdos1011PriceS9A5L7Range44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range44Domain 44 10 := by decide +kernel

theorem erdos1011PriceS9A5L7Range44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range44Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 54) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range44Keys erdos1011PriceS9A5L7Range44Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range44
