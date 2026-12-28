import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange171Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 10, 8, 54⟩,
  ⟨171, 2, 10, 8, 54⟩,
  ⟨171, 8, 10, 6, 52⟩,
  ⟨171, 9, 10, 8, 84⟩,
  ⟨171, 10, 10, 8, 84⟩,
  ⟨171, 32, 10, 10, 54⟩,
  ⟨171, 33, 10, 10, 86⟩,
  ⟨171, 34, 10, 10, 86⟩,
  ⟨171, 40, 10, 10, 84⟩,
  ⟨171, 41, 10, 10, 98⟩,
  ⟨171, 42, 10, 10, 98⟩,
  ⟨171, 128, 10, 10, 54⟩,
  ⟨171, 129, 10, 10, 86⟩,
  ⟨171, 130, 10, 10, 86⟩,
  ⟨171, 136, 10, 10, 84⟩,
  ⟨171, 137, 10, 10, 98⟩,
  ⟨171, 138, 10, 10, 98⟩,
  ⟨171, 160, 8, 12, 78⟩,
  ⟨171, 161, 6, 12, 90⟩,
  ⟨171, 162, 6, 12, 90⟩,
  ⟨171, 168, 8, 12, 90⟩,
  ⟨171, 169, 8, 12, 88⟩,
  ⟨171, 170, 8, 12, 88⟩,
  ⟨172, 4, 10, 10, 44⟩,
  ⟨172, 8, 10, 10, 44⟩,
  ⟨172, 32, 10, 10, 44⟩,
  ⟨172, 36, 10, 12, 66⟩,
  ⟨172, 40, 10, 12, 66⟩,
  ⟨172, 128, 10, 10, 44⟩,
  ⟨172, 132, 10, 12, 66⟩,
  ⟨172, 136, 10, 12, 66⟩,
  ⟨172, 160, 8, 12, 66⟩,
  ⟨172, 164, 8, 12, 70⟩,
  ⟨172, 168, 8, 12, 70⟩,
  ⟨173, 1, 10, 6, 52⟩,
  ⟨173, 4, 10, 8, 54⟩,
  ⟨173, 5, 10, 8, 84⟩,
  ⟨173, 8, 10, 8, 54⟩,
  ⟨173, 9, 10, 8, 84⟩,
  ⟨173, 32, 10, 10, 54⟩,
  ⟨173, 33, 10, 10, 84⟩,
  ⟨173, 36, 10, 10, 86⟩,
  ⟨173, 37, 10, 10, 98⟩,
  ⟨173, 40, 10, 10, 86⟩,
  ⟨173, 41, 10, 10, 98⟩,
  ⟨173, 128, 10, 10, 54⟩,
  ⟨173, 129, 10, 10, 84⟩,
  ⟨173, 132, 10, 10, 86⟩,
  ⟨173, 133, 10, 10, 98⟩,
  ⟨173, 136, 10, 10, 86⟩,
  ⟨173, 137, 10, 10, 98⟩,
  ⟨173, 160, 8, 12, 78⟩,
  ⟨173, 161, 8, 12, 90⟩,
  ⟨173, 164, 6, 12, 90⟩,
  ⟨173, 165, 8, 12, 88⟩,
  ⟨173, 168, 6, 12, 90⟩,
  ⟨173, 169, 8, 12, 88⟩,
  ⟨174, 2, 10, 8, 50⟩,
  ⟨174, 4, 10, 10, 50⟩,
  ⟨174, 8, 10, 8, 50⟩,
  ⟨174, 10, 8, 10, 80⟩,
  ⟨174, 32, 10, 10, 50⟩,
  ⟨174, 34, 8, 10, 80⟩,
  ⟨174, 36, 8, 10, 80⟩,
  ⟨174, 40, 8, 10, 80⟩,
  ⟨174, 42, 8, 10, 92⟩,
  ⟨174, 128, 10, 10, 50⟩,
  ⟨174, 130, 8, 10, 80⟩,
  ⟨174, 132, 8, 10, 80⟩,
  ⟨174, 136, 8, 10, 80⟩,
  ⟨174, 138, 8, 10, 92⟩,
  ⟨174, 160, 8, 10, 80⟩,
  ⟨174, 162, 8, 12, 92⟩,
  ⟨174, 164, 8, 12, 92⟩,
  ⟨174, 168, 8, 12, 92⟩,
  ⟨174, 170, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange171Keys : erdos1011PriceS10A7L5EdgeRange171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange171Domain 171 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange171Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange171Keys erdos1011PriceS10A7L5EdgeRange171Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange171
