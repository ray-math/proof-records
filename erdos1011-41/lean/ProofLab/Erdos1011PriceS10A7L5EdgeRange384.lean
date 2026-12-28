import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange384Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange384Table : List Erdos1011PriceWitness := [
  ⟨384, 128, 10, 12, 32⟩,
  ⟨384, 256, 10, 12, 32⟩,
  ⟨384, 384, 0, 14, 28⟩,
  ⟨385, 1, 10, 10, 42⟩,
  ⟨385, 128, 10, 12, 38⟩,
  ⟨385, 129, 10, 12, 50⟩,
  ⟨385, 256, 10, 12, 38⟩,
  ⟨385, 257, 10, 12, 50⟩,
  ⟨385, 384, 8, 14, 48⟩,
  ⟨385, 385, 0, 14, 42⟩,
  ⟨386, 2, 10, 10, 42⟩,
  ⟨386, 128, 10, 12, 38⟩,
  ⟨386, 130, 10, 12, 50⟩,
  ⟨386, 256, 10, 12, 38⟩,
  ⟨386, 258, 10, 12, 50⟩,
  ⟨386, 384, 8, 14, 48⟩,
  ⟨386, 386, 0, 14, 42⟩,
  ⟨387, 1, 10, 10, 44⟩,
  ⟨387, 2, 10, 10, 44⟩,
  ⟨387, 128, 10, 10, 44⟩,
  ⟨387, 129, 10, 12, 66⟩,
  ⟨387, 130, 10, 12, 66⟩,
  ⟨387, 256, 10, 10, 44⟩,
  ⟨387, 257, 10, 12, 66⟩,
  ⟨387, 258, 10, 12, 66⟩,
  ⟨387, 384, 8, 12, 66⟩,
  ⟨387, 385, 8, 12, 70⟩,
  ⟨387, 386, 8, 12, 70⟩,
  ⟨388, 4, 10, 10, 42⟩,
  ⟨388, 128, 10, 12, 38⟩,
  ⟨388, 132, 10, 12, 50⟩,
  ⟨388, 256, 10, 12, 38⟩,
  ⟨388, 260, 10, 12, 50⟩,
  ⟨388, 384, 8, 14, 48⟩,
  ⟨388, 388, 0, 14, 42⟩,
  ⟨389, 1, 10, 8, 48⟩,
  ⟨389, 4, 10, 8, 48⟩,
  ⟨389, 5, 10, 10, 68⟩,
  ⟨389, 128, 10, 12, 46⟩,
  ⟨389, 129, 10, 12, 68⟩,
  ⟨389, 132, 10, 12, 68⟩,
  ⟨389, 133, 10, 12, 70⟩,
  ⟨389, 256, 10, 12, 46⟩,
  ⟨389, 257, 10, 12, 68⟩,
  ⟨389, 260, 10, 12, 68⟩,
  ⟨389, 261, 10, 12, 70⟩,
  ⟨389, 384, 8, 12, 64⟩,
  ⟨389, 385, 8, 12, 68⟩,
  ⟨389, 388, 8, 12, 68⟩,
  ⟨389, 389, 0, 14, 56⟩,
  ⟨390, 2, 10, 10, 44⟩,
  ⟨390, 4, 10, 10, 44⟩,
  ⟨390, 128, 10, 10, 44⟩,
  ⟨390, 130, 10, 12, 66⟩,
  ⟨390, 132, 10, 12, 66⟩,
  ⟨390, 256, 10, 10, 44⟩,
  ⟨390, 258, 10, 12, 66⟩,
  ⟨390, 260, 10, 12, 66⟩,
  ⟨390, 384, 8, 12, 66⟩,
  ⟨390, 386, 8, 12, 70⟩,
  ⟨390, 388, 8, 12, 70⟩,
  ⟨391, 1, 10, 8, 50⟩,
  ⟨391, 2, 10, 10, 50⟩,
  ⟨391, 4, 10, 8, 50⟩,
  ⟨391, 5, 8, 10, 80⟩,
  ⟨391, 128, 10, 10, 50⟩,
  ⟨391, 129, 8, 10, 80⟩,
  ⟨391, 130, 8, 10, 80⟩,
  ⟨391, 132, 8, 10, 80⟩,
  ⟨391, 133, 8, 10, 92⟩,
  ⟨391, 256, 10, 10, 50⟩,
  ⟨391, 257, 8, 10, 80⟩,
  ⟨391, 258, 8, 10, 80⟩,
  ⟨391, 260, 8, 10, 80⟩,
  ⟨391, 261, 8, 10, 92⟩,
  ⟨391, 384, 8, 10, 80⟩,
  ⟨391, 385, 8, 12, 92⟩,
  ⟨391, 386, 8, 12, 92⟩,
  ⟨391, 388, 8, 12, 92⟩,
  ⟨391, 389, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange384Keys : erdos1011PriceS10A7L5EdgeRange384Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange384Domain 384 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange384Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange384Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange384 {R J : Nat}
    (hR : 384 ≤ R ∧ R < 392) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange384Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange384Keys erdos1011PriceS10A7L5EdgeRange384Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange384
