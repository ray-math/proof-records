import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange44Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 10, 12, 34⟩,
  ⟨44, 8, 10, 10, 36⟩,
  ⟨44, 32, 10, 10, 36⟩,
  ⟨44, 36, 10, 12, 46⟩,
  ⟨44, 40, 10, 12, 48⟩,
  ⟨45, 1, 10, 8, 44⟩,
  ⟨45, 4, 10, 10, 44⟩,
  ⟨45, 5, 10, 10, 66⟩,
  ⟨45, 8, 10, 10, 44⟩,
  ⟨45, 9, 10, 10, 64⟩,
  ⟨45, 32, 10, 8, 44⟩,
  ⟨45, 33, 10, 10, 64⟩,
  ⟨45, 36, 10, 10, 64⟩,
  ⟨45, 37, 10, 10, 68⟩,
  ⟨45, 40, 10, 10, 66⟩,
  ⟨45, 41, 10, 10, 68⟩,
  ⟨46, 2, 10, 10, 46⟩,
  ⟨46, 4, 10, 12, 44⟩,
  ⟨46, 8, 10, 10, 46⟩,
  ⟨46, 10, 10, 10, 68⟩,
  ⟨46, 32, 10, 8, 46⟩,
  ⟨46, 34, 10, 10, 66⟩,
  ⟨46, 36, 10, 12, 66⟩,
  ⟨46, 40, 10, 10, 68⟩,
  ⟨46, 42, 10, 12, 70⟩,
  ⟨47, 1, 10, 8, 54⟩,
  ⟨47, 2, 10, 10, 54⟩,
  ⟨47, 4, 10, 10, 54⟩,
  ⟨47, 5, 10, 10, 86⟩,
  ⟨47, 8, 10, 8, 54⟩,
  ⟨47, 9, 10, 10, 84⟩,
  ⟨47, 10, 10, 10, 86⟩,
  ⟨47, 32, 10, 6, 52⟩,
  ⟨47, 33, 10, 8, 84⟩,
  ⟨47, 34, 10, 10, 84⟩,
  ⟨47, 36, 10, 10, 84⟩,
  ⟨47, 37, 10, 10, 98⟩,
  ⟨47, 40, 10, 8, 84⟩,
  ⟨47, 41, 10, 10, 96⟩,
  ⟨47, 42, 10, 10, 98⟩,
  ⟨48, 16, 10, 12, 28⟩,
  ⟨48, 32, 10, 12, 28⟩,
  ⟨49, 1, 10, 10, 36⟩,
  ⟨49, 16, 10, 12, 34⟩,
  ⟨49, 17, 10, 12, 46⟩,
  ⟨49, 32, 10, 10, 36⟩,
  ⟨49, 33, 10, 12, 48⟩,
  ⟨50, 2, 10, 10, 40⟩,
  ⟨50, 16, 10, 12, 38⟩,
  ⟨50, 18, 10, 12, 48⟩,
  ⟨50, 32, 10, 12, 38⟩,
  ⟨50, 34, 10, 12, 48⟩,
  ⟨51, 1, 10, 10, 44⟩,
  ⟨51, 2, 10, 10, 44⟩,
  ⟨51, 16, 10, 10, 44⟩,
  ⟨51, 17, 10, 10, 66⟩,
  ⟨51, 18, 8, 12, 64⟩,
  ⟨51, 32, 10, 10, 44⟩,
  ⟨51, 33, 10, 10, 68⟩,
  ⟨51, 34, 10, 10, 66⟩,
  ⟨52, 4, 10, 10, 36⟩,
  ⟨52, 16, 10, 10, 36⟩,
  ⟨52, 20, 10, 12, 48⟩,
  ⟨52, 32, 10, 12, 34⟩,
  ⟨52, 36, 10, 12, 46⟩,
  ⟨53, 1, 10, 8, 44⟩,
  ⟨53, 4, 10, 8, 44⟩,
  ⟨53, 5, 10, 10, 64⟩,
  ⟨53, 16, 10, 10, 44⟩,
  ⟨53, 17, 10, 10, 64⟩,
  ⟨53, 20, 10, 10, 66⟩,
  ⟨53, 21, 10, 10, 68⟩,
  ⟨53, 32, 10, 10, 44⟩,
  ⟨53, 33, 10, 10, 66⟩,
  ⟨53, 36, 10, 10, 64⟩,
  ⟨53, 37, 10, 10, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange44Keys : erdos1011PriceS10A6L7EdgeRange44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange44Domain 44 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange44Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 54) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange44Keys erdos1011PriceS10A6L7EdgeRange44Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange44
