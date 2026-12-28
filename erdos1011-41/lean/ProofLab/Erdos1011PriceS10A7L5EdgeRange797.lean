import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange797Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange797Table : List Erdos1011PriceWitness := [
  ⟨797, 1, 8, 6, 56⟩,
  ⟨797, 4, 8, 6, 56⟩,
  ⟨797, 5, 8, 8, 90⟩,
  ⟨797, 8, 8, 8, 56⟩,
  ⟨797, 9, 8, 8, 90⟩,
  ⟨797, 16, 8, 8, 56⟩,
  ⟨797, 20, 8, 8, 90⟩,
  ⟨797, 256, 8, 8, 56⟩,
  ⟨797, 257, 8, 8, 90⟩,
  ⟨797, 260, 8, 8, 90⟩,
  ⟨797, 261, 8, 10, 110⟩,
  ⟨797, 264, 8, 10, 90⟩,
  ⟨797, 265, 8, 10, 110⟩,
  ⟨797, 272, 8, 10, 90⟩,
  ⟨797, 276, 8, 10, 110⟩,
  ⟨797, 512, 8, 8, 56⟩,
  ⟨797, 513, 8, 8, 90⟩,
  ⟨797, 516, 8, 8, 90⟩,
  ⟨797, 517, 8, 10, 110⟩,
  ⟨797, 520, 8, 10, 90⟩,
  ⟨797, 521, 8, 10, 110⟩,
  ⟨797, 528, 8, 10, 90⟩,
  ⟨797, 532, 8, 10, 110⟩,
  ⟨797, 768, 8, 10, 90⟩,
  ⟨797, 769, 8, 10, 110⟩,
  ⟨797, 772, 8, 10, 110⟩,
  ⟨797, 773, 8, 12, 118⟩,
  ⟨797, 776, 6, 12, 108⟩,
  ⟨797, 777, 6, 12, 114⟩,
  ⟨797, 784, 6, 12, 108⟩,
  ⟨797, 788, 6, 12, 114⟩,
  ⟨798, 2, 8, 6, 56⟩,
  ⟨798, 4, 8, 8, 56⟩,
  ⟨798, 8, 8, 8, 56⟩,
  ⟨798, 10, 8, 8, 90⟩,
  ⟨798, 16, 8, 6, 56⟩,
  ⟨798, 18, 8, 8, 90⟩,
  ⟨798, 20, 8, 8, 90⟩,
  ⟨798, 256, 8, 8, 56⟩,
  ⟨798, 258, 8, 8, 90⟩,
  ⟨798, 260, 8, 10, 90⟩,
  ⟨798, 264, 8, 10, 90⟩,
  ⟨798, 266, 8, 10, 110⟩,
  ⟨798, 272, 8, 8, 90⟩,
  ⟨798, 274, 8, 10, 110⟩,
  ⟨798, 276, 8, 10, 110⟩,
  ⟨798, 512, 8, 8, 56⟩,
  ⟨798, 514, 8, 8, 90⟩,
  ⟨798, 516, 8, 10, 90⟩,
  ⟨798, 520, 8, 10, 90⟩,
  ⟨798, 522, 8, 10, 110⟩,
  ⟨798, 528, 8, 8, 90⟩,
  ⟨798, 530, 8, 10, 110⟩,
  ⟨798, 532, 8, 10, 110⟩,
  ⟨798, 768, 8, 10, 90⟩,
  ⟨798, 770, 8, 10, 110⟩,
  ⟨798, 772, 6, 12, 108⟩,
  ⟨798, 776, 6, 12, 108⟩,
  ⟨798, 778, 6, 12, 114⟩,
  ⟨798, 784, 8, 10, 110⟩,
  ⟨798, 786, 8, 12, 118⟩,
  ⟨798, 788, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange797Keys : erdos1011PriceS10A7L5EdgeRange797Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange797Domain 797 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange797Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange797Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange797 {R J : Nat}
    (hR : 797 ≤ R ∧ R < 799) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange797Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange797Keys erdos1011PriceS10A7L5EdgeRange797Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange797
