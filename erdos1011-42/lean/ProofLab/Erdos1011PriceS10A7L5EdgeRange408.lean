import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange408Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange408Table : List Erdos1011PriceWitness := [
  ⟨408, 8, 10, 10, 44⟩,
  ⟨408, 16, 10, 10, 44⟩,
  ⟨408, 128, 10, 10, 44⟩,
  ⟨408, 136, 10, 12, 66⟩,
  ⟨408, 144, 10, 12, 66⟩,
  ⟨408, 256, 10, 10, 44⟩,
  ⟨408, 264, 10, 12, 66⟩,
  ⟨408, 272, 10, 12, 66⟩,
  ⟨408, 384, 8, 12, 66⟩,
  ⟨408, 392, 8, 12, 70⟩,
  ⟨408, 400, 8, 12, 70⟩,
  ⟨409, 1, 10, 8, 50⟩,
  ⟨409, 8, 10, 8, 50⟩,
  ⟨409, 9, 8, 10, 80⟩,
  ⟨409, 16, 10, 10, 50⟩,
  ⟨409, 128, 10, 10, 50⟩,
  ⟨409, 129, 8, 10, 80⟩,
  ⟨409, 136, 8, 10, 80⟩,
  ⟨409, 137, 8, 10, 92⟩,
  ⟨409, 144, 8, 10, 80⟩,
  ⟨409, 256, 10, 10, 50⟩,
  ⟨409, 257, 8, 10, 80⟩,
  ⟨409, 264, 8, 10, 80⟩,
  ⟨409, 265, 8, 10, 92⟩,
  ⟨409, 272, 8, 10, 80⟩,
  ⟨409, 384, 8, 10, 80⟩,
  ⟨409, 385, 8, 12, 92⟩,
  ⟨409, 392, 8, 12, 92⟩,
  ⟨409, 393, 8, 12, 90⟩,
  ⟨409, 400, 8, 12, 92⟩,
  ⟨410, 2, 10, 6, 52⟩,
  ⟨410, 8, 10, 8, 54⟩,
  ⟨410, 10, 10, 8, 84⟩,
  ⟨410, 16, 10, 8, 54⟩,
  ⟨410, 18, 10, 8, 84⟩,
  ⟨410, 128, 10, 10, 54⟩,
  ⟨410, 130, 10, 10, 84⟩,
  ⟨410, 136, 10, 10, 86⟩,
  ⟨410, 138, 10, 10, 98⟩,
  ⟨410, 144, 10, 10, 86⟩,
  ⟨410, 146, 10, 10, 98⟩,
  ⟨410, 256, 10, 10, 54⟩,
  ⟨410, 258, 10, 10, 84⟩,
  ⟨410, 264, 10, 10, 86⟩,
  ⟨410, 266, 10, 10, 98⟩,
  ⟨410, 272, 10, 10, 86⟩,
  ⟨410, 274, 10, 10, 98⟩,
  ⟨410, 384, 8, 12, 78⟩,
  ⟨410, 386, 8, 12, 90⟩,
  ⟨410, 392, 6, 12, 90⟩,
  ⟨410, 394, 8, 12, 88⟩,
  ⟨410, 400, 6, 12, 90⟩,
  ⟨410, 402, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange408Keys : erdos1011PriceS10A7L5EdgeRange408Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange408Domain 408 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange408Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange408Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange408 {R J : Nat}
    (hR : 408 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange408Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange408Keys erdos1011PriceS10A7L5EdgeRange408Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange408
