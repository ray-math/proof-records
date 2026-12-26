import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange239Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange239Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 6, 4, 52⟩,
  ⟨239, 2, 6, 6, 52⟩,
  ⟨239, 4, 6, 6, 52⟩,
  ⟨239, 5, 6, 6, 84⟩,
  ⟨239, 8, 6, 4, 52⟩,
  ⟨239, 9, 6, 6, 84⟩,
  ⟨239, 10, 6, 6, 84⟩,
  ⟨239, 32, 6, 6, 52⟩,
  ⟨239, 33, 6, 6, 84⟩,
  ⟨239, 34, 6, 8, 84⟩,
  ⟨239, 36, 6, 8, 84⟩,
  ⟨239, 37, 6, 8, 106⟩,
  ⟨239, 40, 6, 6, 84⟩,
  ⟨239, 41, 6, 8, 106⟩,
  ⟨239, 42, 6, 8, 106⟩,
  ⟨239, 64, 6, 6, 52⟩,
  ⟨239, 65, 6, 6, 84⟩,
  ⟨239, 66, 6, 8, 84⟩,
  ⟨239, 68, 6, 8, 84⟩,
  ⟨239, 69, 6, 8, 106⟩,
  ⟨239, 72, 6, 6, 84⟩,
  ⟨239, 73, 6, 8, 106⟩,
  ⟨239, 74, 6, 8, 106⟩,
  ⟨239, 96, 6, 8, 84⟩,
  ⟨239, 97, 6, 8, 106⟩,
  ⟨239, 98, 4, 10, 106⟩,
  ⟨239, 100, 4, 10, 106⟩,
  ⟨239, 101, 4, 10, 116⟩,
  ⟨239, 104, 6, 8, 106⟩,
  ⟨239, 105, 5, 10, 120⟩,
  ⟨239, 106, 4, 10, 116⟩,
  ⟨239, 128, 6, 6, 52⟩,
  ⟨239, 129, 6, 6, 84⟩,
  ⟨239, 130, 6, 8, 84⟩,
  ⟨239, 132, 6, 8, 84⟩,
  ⟨239, 133, 6, 8, 106⟩,
  ⟨239, 136, 6, 6, 84⟩,
  ⟨239, 137, 6, 8, 106⟩,
  ⟨239, 138, 6, 8, 106⟩,
  ⟨239, 160, 6, 8, 84⟩,
  ⟨239, 161, 6, 8, 106⟩,
  ⟨239, 162, 4, 10, 106⟩,
  ⟨239, 164, 4, 10, 106⟩,
  ⟨239, 165, 4, 10, 116⟩,
  ⟨239, 168, 6, 8, 106⟩,
  ⟨239, 169, 5, 10, 120⟩,
  ⟨239, 170, 4, 10, 116⟩,
  ⟨239, 192, 6, 8, 84⟩,
  ⟨239, 193, 6, 8, 106⟩,
  ⟨239, 194, 4, 10, 106⟩,
  ⟨239, 196, 4, 10, 106⟩,
  ⟨239, 197, 4, 10, 116⟩,
  ⟨239, 200, 6, 8, 106⟩,
  ⟨239, 201, 5, 10, 120⟩,
  ⟨239, 202, 4, 10, 116⟩,
  ⟨239, 224, 4, 10, 104⟩,
  ⟨239, 225, 4, 10, 114⟩,
  ⟨239, 226, 4, 12, 112⟩,
  ⟨239, 228, 4, 12, 112⟩,
  ⟨239, 229, 4, 12, 116⟩,
  ⟨239, 232, 4, 10, 114⟩,
  ⟨239, 233, 4, 12, 122⟩,
  ⟨239, 234, 4, 12, 116⟩,
  ⟨240, 16, 10, 8, 38⟩,
  ⟨240, 32, 10, 10, 40⟩,
  ⟨240, 48, 10, 10, 60⟩,
  ⟨240, 64, 10, 10, 40⟩,
  ⟨240, 80, 10, 10, 60⟩,
  ⟨240, 96, 8, 12, 62⟩,
  ⟨240, 112, 8, 12, 66⟩,
  ⟨240, 128, 10, 10, 40⟩,
  ⟨240, 144, 10, 10, 60⟩,
  ⟨240, 160, 8, 12, 62⟩,
  ⟨240, 176, 8, 12, 66⟩,
  ⟨240, 192, 8, 12, 62⟩,
  ⟨240, 208, 8, 12, 66⟩,
  ⟨240, 224, 6, 12, 64⟩,
  ⟨240, 240, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange239Keys : erdos1011PriceS10A7L5EdgeRange239Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange239Domain 239 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange239Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange239Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange239 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange239Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange239Keys erdos1011PriceS10A7L5EdgeRange239Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange239
