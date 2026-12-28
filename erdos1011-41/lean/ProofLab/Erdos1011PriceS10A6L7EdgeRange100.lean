import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange100Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange100Table : List Erdos1011PriceWitness := [
  ⟨100, 4, 10, 10, 40⟩,
  ⟨100, 32, 10, 12, 38⟩,
  ⟨100, 36, 10, 12, 48⟩,
  ⟨100, 64, 10, 12, 38⟩,
  ⟨100, 68, 10, 12, 48⟩,
  ⟨101, 1, 10, 10, 46⟩,
  ⟨101, 4, 10, 8, 46⟩,
  ⟨101, 5, 10, 10, 68⟩,
  ⟨101, 32, 10, 10, 46⟩,
  ⟨101, 33, 10, 10, 68⟩,
  ⟨101, 36, 10, 10, 66⟩,
  ⟨101, 37, 10, 12, 70⟩,
  ⟨101, 64, 10, 12, 44⟩,
  ⟨101, 68, 10, 12, 66⟩,
  ⟨102, 2, 10, 10, 44⟩,
  ⟨102, 4, 10, 10, 44⟩,
  ⟨102, 32, 10, 10, 44⟩,
  ⟨102, 34, 10, 10, 66⟩,
  ⟨102, 36, 8, 12, 64⟩,
  ⟨102, 64, 10, 10, 44⟩,
  ⟨102, 66, 10, 10, 68⟩,
  ⟨102, 68, 10, 10, 66⟩,
  ⟨103, 1, 10, 10, 50⟩,
  ⟨103, 2, 10, 10, 50⟩,
  ⟨103, 4, 10, 8, 50⟩,
  ⟨103, 5, 8, 10, 80⟩,
  ⟨103, 32, 10, 8, 50⟩,
  ⟨103, 33, 8, 10, 80⟩,
  ⟨103, 34, 8, 10, 80⟩,
  ⟨103, 36, 8, 10, 80⟩,
  ⟨103, 37, 8, 10, 92⟩,
  ⟨103, 64, 10, 10, 50⟩,
  ⟨103, 66, 8, 10, 80⟩,
  ⟨103, 68, 8, 10, 80⟩,
  ⟨104, 8, 10, 10, 36⟩,
  ⟨104, 32, 10, 10, 36⟩,
  ⟨104, 40, 10, 12, 48⟩,
  ⟨104, 64, 10, 12, 34⟩,
  ⟨104, 72, 10, 12, 46⟩,
  ⟨105, 1, 10, 10, 46⟩,
  ⟨105, 8, 10, 8, 46⟩,
  ⟨105, 9, 10, 10, 66⟩,
  ⟨105, 32, 10, 10, 46⟩,
  ⟨105, 33, 10, 10, 68⟩,
  ⟨105, 40, 10, 10, 68⟩,
  ⟨105, 41, 10, 12, 70⟩,
  ⟨105, 64, 10, 12, 44⟩,
  ⟨105, 72, 10, 12, 66⟩,
  ⟨106, 2, 10, 8, 44⟩,
  ⟨106, 8, 10, 8, 44⟩,
  ⟨106, 10, 10, 10, 64⟩,
  ⟨106, 32, 10, 10, 44⟩,
  ⟨106, 34, 10, 10, 64⟩,
  ⟨106, 40, 10, 10, 66⟩,
  ⟨106, 42, 10, 10, 68⟩,
  ⟨106, 64, 10, 10, 44⟩,
  ⟨106, 66, 10, 10, 66⟩,
  ⟨106, 72, 10, 10, 64⟩,
  ⟨106, 74, 10, 10, 68⟩,
  ⟨107, 1, 10, 10, 54⟩,
  ⟨107, 2, 10, 8, 54⟩,
  ⟨107, 8, 10, 6, 52⟩,
  ⟨107, 9, 10, 10, 84⟩,
  ⟨107, 10, 10, 8, 84⟩,
  ⟨107, 32, 10, 8, 54⟩,
  ⟨107, 33, 10, 10, 86⟩,
  ⟨107, 34, 10, 10, 84⟩,
  ⟨107, 40, 10, 8, 84⟩,
  ⟨107, 41, 10, 10, 98⟩,
  ⟨107, 42, 10, 10, 96⟩,
  ⟨107, 64, 10, 10, 54⟩,
  ⟨107, 66, 10, 10, 86⟩,
  ⟨107, 72, 10, 10, 84⟩,
  ⟨107, 74, 10, 10, 98⟩]

theorem erdos1011PriceS10A6L7EdgeRange100Keys : erdos1011PriceS10A6L7EdgeRange100Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange100Domain 100 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange100Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange100Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange100 {R J : Nat}
    (hR : 100 ≤ R ∧ R < 108) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange100Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange100Keys erdos1011PriceS10A6L7EdgeRange100Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange100
