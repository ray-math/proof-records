import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange496Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange496Table : List Erdos1011PriceWitness := [
  ⟨496, 16, 8, 6, 40⟩,
  ⟨496, 32, 8, 8, 40⟩,
  ⟨496, 64, 8, 6, 40⟩,
  ⟨496, 80, 8, 8, 64⟩,
  ⟨496, 128, 8, 8, 40⟩,
  ⟨496, 144, 8, 8, 66⟩,
  ⟨496, 160, 6, 10, 66⟩,
  ⟨496, 192, 8, 8, 66⟩,
  ⟨496, 208, 6, 10, 78⟩,
  ⟨496, 256, 8, 8, 40⟩,
  ⟨496, 272, 8, 8, 66⟩,
  ⟨496, 288, 6, 10, 66⟩,
  ⟨496, 320, 8, 8, 66⟩,
  ⟨496, 336, 6, 10, 78⟩,
  ⟨496, 384, 6, 10, 66⟩,
  ⟨496, 400, 6, 10, 76⟩,
  ⟨496, 416, 6, 10, 76⟩,
  ⟨496, 448, 6, 10, 76⟩,
  ⟨496, 464, 6, 10, 78⟩,
  ⟨497, 1, 6, 6, 44⟩,
  ⟨497, 16, 6, 6, 44⟩,
  ⟨497, 17, 6, 6, 70⟩,
  ⟨497, 32, 6, 6, 44⟩,
  ⟨497, 33, 6, 8, 70⟩,
  ⟨497, 64, 6, 6, 44⟩,
  ⟨497, 80, 6, 8, 70⟩,
  ⟨497, 128, 6, 6, 44⟩,
  ⟨497, 129, 6, 8, 70⟩,
  ⟨497, 144, 6, 8, 70⟩,
  ⟨497, 145, 6, 8, 86⟩,
  ⟨497, 160, 6, 8, 70⟩,
  ⟨497, 161, 6, 8, 88⟩,
  ⟨497, 192, 6, 8, 70⟩,
  ⟨497, 208, 6, 8, 88⟩,
  ⟨497, 256, 6, 6, 44⟩,
  ⟨497, 257, 6, 8, 70⟩,
  ⟨497, 272, 6, 8, 70⟩,
  ⟨497, 273, 6, 8, 86⟩,
  ⟨497, 288, 6, 8, 70⟩,
  ⟨497, 289, 6, 8, 88⟩,
  ⟨497, 320, 6, 8, 70⟩,
  ⟨497, 336, 6, 8, 88⟩,
  ⟨497, 384, 6, 8, 70⟩,
  ⟨497, 385, 6, 8, 88⟩,
  ⟨497, 400, 6, 8, 88⟩,
  ⟨497, 401, 6, 10, 94⟩,
  ⟨497, 416, 4, 10, 88⟩,
  ⟨497, 417, 4, 10, 94⟩,
  ⟨497, 448, 4, 10, 88⟩,
  ⟨497, 464, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange496Keys : erdos1011PriceS10A6L7EdgeRange496Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange496Domain 496 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange496Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange496Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange496 {R J : Nat}
    (hR : 496 ≤ R ∧ R < 498) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange496Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange496Keys erdos1011PriceS10A6L7EdgeRange496Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange496
