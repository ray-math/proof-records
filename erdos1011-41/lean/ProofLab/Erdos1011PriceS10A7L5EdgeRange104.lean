import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange104Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange104Table : List Erdos1011PriceWitness := [
  ⟨104, 8, 10, 10, 42⟩,
  ⟨104, 32, 10, 12, 38⟩,
  ⟨104, 40, 10, 12, 50⟩,
  ⟨104, 64, 10, 12, 38⟩,
  ⟨104, 72, 10, 12, 50⟩,
  ⟨104, 96, 8, 14, 48⟩,
  ⟨104, 104, 0, 14, 42⟩,
  ⟨105, 1, 10, 8, 48⟩,
  ⟨105, 8, 10, 8, 48⟩,
  ⟨105, 9, 10, 10, 68⟩,
  ⟨105, 32, 10, 12, 46⟩,
  ⟨105, 33, 10, 12, 68⟩,
  ⟨105, 40, 10, 12, 68⟩,
  ⟨105, 41, 10, 12, 70⟩,
  ⟨105, 64, 10, 12, 46⟩,
  ⟨105, 65, 10, 12, 68⟩,
  ⟨105, 72, 10, 12, 68⟩,
  ⟨105, 73, 10, 12, 70⟩,
  ⟨105, 96, 8, 12, 64⟩,
  ⟨105, 97, 8, 12, 68⟩,
  ⟨105, 104, 8, 12, 68⟩,
  ⟨105, 105, 0, 14, 56⟩,
  ⟨106, 2, 10, 8, 48⟩,
  ⟨106, 8, 10, 8, 48⟩,
  ⟨106, 10, 10, 10, 68⟩,
  ⟨106, 32, 10, 12, 46⟩,
  ⟨106, 34, 10, 12, 68⟩,
  ⟨106, 40, 10, 12, 68⟩,
  ⟨106, 42, 10, 12, 70⟩,
  ⟨106, 64, 10, 12, 46⟩,
  ⟨106, 66, 10, 12, 68⟩,
  ⟨106, 72, 10, 12, 68⟩,
  ⟨106, 74, 10, 12, 70⟩,
  ⟨106, 96, 8, 12, 64⟩,
  ⟨106, 98, 8, 12, 68⟩,
  ⟨106, 104, 8, 12, 68⟩,
  ⟨106, 106, 0, 14, 56⟩,
  ⟨107, 1, 10, 8, 54⟩,
  ⟨107, 2, 10, 8, 54⟩,
  ⟨107, 8, 10, 6, 52⟩,
  ⟨107, 9, 10, 8, 84⟩,
  ⟨107, 10, 10, 8, 84⟩,
  ⟨107, 32, 10, 10, 54⟩,
  ⟨107, 33, 10, 10, 86⟩,
  ⟨107, 34, 10, 10, 86⟩,
  ⟨107, 40, 10, 10, 84⟩,
  ⟨107, 41, 10, 10, 98⟩,
  ⟨107, 42, 10, 10, 98⟩,
  ⟨107, 64, 10, 10, 54⟩,
  ⟨107, 65, 10, 10, 86⟩,
  ⟨107, 66, 10, 10, 86⟩,
  ⟨107, 72, 10, 10, 84⟩,
  ⟨107, 73, 10, 10, 98⟩,
  ⟨107, 74, 10, 10, 98⟩,
  ⟨107, 96, 8, 12, 78⟩,
  ⟨107, 97, 6, 12, 90⟩,
  ⟨107, 98, 6, 12, 90⟩,
  ⟨107, 104, 8, 12, 90⟩,
  ⟨107, 105, 8, 12, 88⟩,
  ⟨107, 106, 8, 12, 88⟩,
  ⟨108, 4, 10, 10, 44⟩,
  ⟨108, 8, 10, 10, 44⟩,
  ⟨108, 32, 10, 10, 44⟩,
  ⟨108, 36, 10, 12, 66⟩,
  ⟨108, 40, 10, 12, 66⟩,
  ⟨108, 64, 10, 10, 44⟩,
  ⟨108, 68, 10, 12, 66⟩,
  ⟨108, 72, 10, 12, 66⟩,
  ⟨108, 96, 8, 12, 66⟩,
  ⟨108, 100, 8, 12, 70⟩,
  ⟨108, 104, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange104Keys : erdos1011PriceS10A7L5EdgeRange104Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange104Domain 104 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange104Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange104Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange104 {R J : Nat}
    (hR : 104 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange104Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange104Keys erdos1011PriceS10A7L5EdgeRange104Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange104
