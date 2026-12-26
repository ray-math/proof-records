import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange125Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 8, 6, 56⟩,
  ⟨125, 4, 8, 6, 56⟩,
  ⟨125, 5, 8, 8, 90⟩,
  ⟨125, 8, 8, 8, 56⟩,
  ⟨125, 9, 8, 8, 90⟩,
  ⟨125, 16, 8, 8, 56⟩,
  ⟨125, 20, 8, 8, 90⟩,
  ⟨125, 32, 8, 8, 56⟩,
  ⟨125, 33, 8, 8, 90⟩,
  ⟨125, 36, 8, 8, 90⟩,
  ⟨125, 37, 8, 10, 110⟩,
  ⟨125, 40, 8, 10, 90⟩,
  ⟨125, 41, 8, 10, 110⟩,
  ⟨125, 48, 8, 10, 90⟩,
  ⟨125, 52, 8, 10, 110⟩,
  ⟨125, 64, 8, 8, 56⟩,
  ⟨125, 65, 8, 8, 90⟩,
  ⟨125, 68, 8, 8, 90⟩,
  ⟨125, 69, 8, 10, 110⟩,
  ⟨125, 72, 8, 10, 90⟩,
  ⟨125, 73, 8, 10, 110⟩,
  ⟨125, 80, 8, 10, 90⟩,
  ⟨125, 84, 8, 10, 110⟩,
  ⟨125, 96, 8, 10, 90⟩,
  ⟨125, 97, 8, 10, 110⟩,
  ⟨125, 100, 8, 10, 110⟩,
  ⟨125, 101, 8, 12, 118⟩,
  ⟨125, 104, 6, 12, 108⟩,
  ⟨125, 105, 6, 12, 114⟩,
  ⟨125, 112, 6, 12, 108⟩,
  ⟨125, 116, 6, 12, 114⟩,
  ⟨126, 2, 8, 6, 56⟩,
  ⟨126, 4, 8, 8, 56⟩,
  ⟨126, 8, 8, 8, 56⟩,
  ⟨126, 10, 8, 8, 90⟩,
  ⟨126, 16, 8, 6, 56⟩,
  ⟨126, 18, 8, 8, 90⟩,
  ⟨126, 20, 8, 8, 90⟩,
  ⟨126, 32, 8, 8, 56⟩,
  ⟨126, 34, 8, 8, 90⟩,
  ⟨126, 36, 8, 10, 90⟩,
  ⟨126, 40, 8, 10, 90⟩,
  ⟨126, 42, 8, 10, 110⟩,
  ⟨126, 48, 8, 8, 90⟩,
  ⟨126, 50, 8, 10, 110⟩,
  ⟨126, 52, 8, 10, 110⟩,
  ⟨126, 64, 8, 8, 56⟩,
  ⟨126, 66, 8, 8, 90⟩,
  ⟨126, 68, 8, 10, 90⟩,
  ⟨126, 72, 8, 10, 90⟩,
  ⟨126, 74, 8, 10, 110⟩,
  ⟨126, 80, 8, 8, 90⟩,
  ⟨126, 82, 8, 10, 110⟩,
  ⟨126, 84, 8, 10, 110⟩,
  ⟨126, 96, 8, 10, 90⟩,
  ⟨126, 98, 8, 10, 110⟩,
  ⟨126, 100, 6, 12, 108⟩,
  ⟨126, 104, 6, 12, 108⟩,
  ⟨126, 106, 6, 12, 114⟩,
  ⟨126, 112, 8, 10, 110⟩,
  ⟨126, 114, 8, 12, 118⟩,
  ⟨126, 116, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange125Keys : erdos1011PriceS10A7L5EdgeRange125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange125Domain 125 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange125Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 127) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange125Keys erdos1011PriceS10A7L5EdgeRange125Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange125
