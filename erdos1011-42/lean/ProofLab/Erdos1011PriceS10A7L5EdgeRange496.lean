import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange496Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange496Table : List Erdos1011PriceWitness := [
  ⟨496, 16, 8, 6, 38⟩,
  ⟨496, 32, 8, 8, 40⟩,
  ⟨496, 48, 8, 8, 64⟩,
  ⟨496, 64, 8, 8, 40⟩,
  ⟨496, 80, 8, 8, 64⟩,
  ⟨496, 96, 6, 10, 68⟩,
  ⟨496, 112, 6, 10, 78⟩,
  ⟨496, 128, 8, 8, 40⟩,
  ⟨496, 144, 8, 8, 64⟩,
  ⟨496, 160, 6, 10, 68⟩,
  ⟨496, 176, 6, 10, 78⟩,
  ⟨496, 192, 6, 10, 68⟩,
  ⟨496, 208, 6, 10, 78⟩,
  ⟨496, 224, 6, 10, 78⟩,
  ⟨496, 240, 6, 12, 78⟩,
  ⟨496, 256, 8, 8, 40⟩,
  ⟨496, 272, 8, 8, 64⟩,
  ⟨496, 288, 6, 10, 68⟩,
  ⟨496, 304, 6, 10, 78⟩,
  ⟨496, 320, 6, 10, 68⟩,
  ⟨496, 336, 6, 10, 78⟩,
  ⟨496, 352, 6, 10, 78⟩,
  ⟨496, 368, 6, 12, 78⟩,
  ⟨496, 384, 6, 10, 68⟩,
  ⟨496, 400, 6, 10, 78⟩,
  ⟨496, 416, 6, 10, 78⟩,
  ⟨496, 432, 6, 12, 78⟩,
  ⟨496, 448, 6, 10, 78⟩,
  ⟨496, 464, 6, 12, 78⟩,
  ⟨496, 480, 4, 12, 74⟩,
  ⟨496, 496, 0, 12, 70⟩,
  ⟨497, 1, 6, 6, 44⟩,
  ⟨497, 16, 6, 6, 44⟩,
  ⟨497, 32, 6, 6, 44⟩,
  ⟨497, 33, 6, 8, 70⟩,
  ⟨497, 48, 6, 8, 70⟩,
  ⟨497, 64, 6, 6, 44⟩,
  ⟨497, 65, 6, 8, 70⟩,
  ⟨497, 80, 6, 8, 70⟩,
  ⟨497, 96, 6, 8, 70⟩,
  ⟨497, 97, 6, 8, 88⟩,
  ⟨497, 112, 6, 8, 88⟩,
  ⟨497, 128, 6, 6, 44⟩,
  ⟨497, 129, 6, 8, 70⟩,
  ⟨497, 144, 6, 8, 70⟩,
  ⟨497, 160, 6, 8, 70⟩,
  ⟨497, 161, 6, 8, 88⟩,
  ⟨497, 176, 6, 8, 88⟩,
  ⟨497, 192, 6, 8, 70⟩,
  ⟨497, 193, 6, 8, 88⟩,
  ⟨497, 208, 6, 8, 88⟩,
  ⟨497, 224, 4, 10, 88⟩,
  ⟨497, 225, 4, 10, 94⟩,
  ⟨497, 240, 4, 10, 94⟩,
  ⟨497, 256, 6, 6, 44⟩,
  ⟨497, 257, 6, 8, 70⟩,
  ⟨497, 272, 6, 8, 70⟩,
  ⟨497, 288, 6, 8, 70⟩,
  ⟨497, 289, 6, 8, 88⟩,
  ⟨497, 304, 6, 8, 88⟩,
  ⟨497, 320, 6, 8, 70⟩,
  ⟨497, 321, 6, 8, 88⟩,
  ⟨497, 336, 6, 8, 88⟩,
  ⟨497, 352, 4, 10, 88⟩,
  ⟨497, 353, 4, 10, 94⟩,
  ⟨497, 368, 4, 10, 94⟩,
  ⟨497, 384, 6, 8, 70⟩,
  ⟨497, 385, 6, 8, 88⟩,
  ⟨497, 400, 6, 8, 88⟩,
  ⟨497, 416, 4, 10, 88⟩,
  ⟨497, 417, 4, 10, 94⟩,
  ⟨497, 432, 4, 10, 94⟩,
  ⟨497, 448, 4, 10, 88⟩,
  ⟨497, 449, 4, 10, 94⟩,
  ⟨497, 464, 4, 10, 94⟩,
  ⟨497, 480, 4, 12, 90⟩,
  ⟨497, 481, 2, 12, 90⟩,
  ⟨497, 496, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange496Keys : erdos1011PriceS10A7L5EdgeRange496Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange496Domain 496 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange496Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange496Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange496 {R J : Nat}
    (hR : 496 ≤ R ∧ R < 498) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange496Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange496Keys erdos1011PriceS10A7L5EdgeRange496Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange496
