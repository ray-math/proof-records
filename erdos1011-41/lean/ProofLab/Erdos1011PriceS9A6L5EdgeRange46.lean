import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange46Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 10, 8, 40⟩,
  ⟨46, 4, 10, 10, 40⟩,
  ⟨46, 8, 10, 8, 40⟩,
  ⟨46, 10, 8, 10, 60⟩,
  ⟨46, 32, 10, 10, 40⟩,
  ⟨46, 34, 8, 10, 60⟩,
  ⟨46, 36, 8, 10, 60⟩,
  ⟨46, 40, 8, 10, 60⟩,
  ⟨46, 42, 8, 10, 64⟩,
  ⟨47, 1, 8, 6, 46⟩,
  ⟨47, 2, 8, 8, 46⟩,
  ⟨47, 4, 8, 8, 46⟩,
  ⟨47, 5, 8, 8, 72⟩,
  ⟨47, 8, 8, 6, 46⟩,
  ⟨47, 9, 8, 8, 72⟩,
  ⟨47, 10, 8, 8, 72⟩,
  ⟨47, 32, 8, 8, 46⟩,
  ⟨47, 33, 8, 8, 72⟩,
  ⟨47, 34, 8, 10, 72⟩,
  ⟨47, 36, 8, 10, 72⟩,
  ⟨47, 37, 6, 10, 84⟩,
  ⟨47, 40, 8, 8, 72⟩,
  ⟨47, 41, 8, 10, 84⟩,
  ⟨47, 42, 6, 10, 84⟩,
  ⟨48, 16, 10, 10, 26⟩,
  ⟨48, 32, 10, 12, 22⟩,
  ⟨48, 48, 0, 12, 24⟩,
  ⟨49, 1, 10, 10, 32⟩,
  ⟨49, 16, 10, 10, 32⟩,
  ⟨49, 32, 10, 10, 32⟩,
  ⟨49, 33, 8, 12, 44⟩,
  ⟨49, 48, 8, 12, 44⟩,
  ⟨50, 2, 10, 8, 34⟩,
  ⟨50, 16, 10, 8, 34⟩,
  ⟨50, 18, 10, 10, 44⟩,
  ⟨50, 32, 8, 12, 32⟩,
  ⟨50, 34, 8, 12, 42⟩,
  ⟨50, 48, 8, 12, 42⟩,
  ⟨50, 50, 0, 12, 36⟩,
  ⟨51, 1, 10, 10, 40⟩,
  ⟨51, 2, 10, 8, 40⟩,
  ⟨51, 16, 10, 8, 40⟩,
  ⟨51, 18, 8, 10, 60⟩,
  ⟨51, 32, 10, 10, 40⟩,
  ⟨51, 33, 8, 10, 60⟩,
  ⟨51, 34, 8, 10, 60⟩,
  ⟨51, 48, 8, 10, 60⟩,
  ⟨51, 50, 8, 10, 64⟩,
  ⟨52, 4, 10, 8, 34⟩,
  ⟨52, 16, 10, 8, 34⟩,
  ⟨52, 20, 10, 10, 44⟩,
  ⟨52, 32, 8, 12, 32⟩,
  ⟨52, 36, 8, 12, 42⟩,
  ⟨52, 48, 8, 12, 42⟩,
  ⟨52, 52, 0, 12, 36⟩,
  ⟨53, 1, 10, 8, 42⟩,
  ⟨53, 4, 10, 6, 40⟩,
  ⟨53, 5, 10, 8, 62⟩,
  ⟨53, 16, 10, 8, 42⟩,
  ⟨53, 20, 10, 8, 62⟩,
  ⟨53, 32, 8, 10, 40⟩,
  ⟨53, 33, 8, 10, 58⟩,
  ⟨53, 36, 8, 10, 58⟩,
  ⟨53, 37, 8, 10, 62⟩,
  ⟨53, 48, 8, 10, 58⟩,
  ⟨53, 52, 8, 10, 62⟩,
  ⟨54, 2, 10, 8, 42⟩,
  ⟨54, 4, 10, 8, 42⟩,
  ⟨54, 16, 10, 6, 40⟩,
  ⟨54, 18, 10, 8, 62⟩,
  ⟨54, 20, 10, 8, 62⟩,
  ⟨54, 32, 8, 10, 40⟩,
  ⟨54, 34, 8, 10, 58⟩,
  ⟨54, 36, 8, 10, 58⟩,
  ⟨54, 48, 8, 10, 58⟩,
  ⟨54, 50, 8, 10, 62⟩,
  ⟨54, 52, 8, 10, 62⟩]

theorem erdos1011PriceS9A6L5EdgeRange46Keys : erdos1011PriceS9A6L5EdgeRange46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange46Domain 46 9 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange46Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange46Keys erdos1011PriceS9A6L5EdgeRange46Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange46
