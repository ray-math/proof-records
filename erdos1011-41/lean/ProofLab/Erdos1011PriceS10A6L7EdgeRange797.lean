import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange797Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange797Table : List Erdos1011PriceWitness := [
  ⟨797, 1, 8, 4, 46⟩,
  ⟨797, 4, 8, 6, 46⟩,
  ⟨797, 5, 6, 6, 76⟩,
  ⟨797, 8, 6, 8, 48⟩,
  ⟨797, 9, 6, 8, 74⟩,
  ⟨797, 16, 8, 6, 48⟩,
  ⟨797, 17, 6, 6, 74⟩,
  ⟨797, 20, 6, 6, 76⟩,
  ⟨797, 21, 6, 8, 90⟩,
  ⟨797, 256, 6, 8, 48⟩,
  ⟨797, 257, 6, 8, 74⟩,
  ⟨797, 260, 6, 8, 74⟩,
  ⟨797, 261, 6, 8, 90⟩,
  ⟨797, 264, 6, 8, 74⟩,
  ⟨797, 265, 6, 8, 90⟩,
  ⟨797, 272, 6, 8, 74⟩,
  ⟨797, 273, 6, 8, 88⟩,
  ⟨797, 276, 6, 8, 90⟩,
  ⟨797, 277, 6, 8, 96⟩,
  ⟨797, 512, 6, 8, 48⟩,
  ⟨797, 513, 6, 8, 74⟩,
  ⟨797, 516, 6, 8, 74⟩,
  ⟨797, 517, 6, 8, 90⟩,
  ⟨797, 520, 6, 8, 74⟩,
  ⟨797, 521, 6, 8, 90⟩,
  ⟨797, 528, 6, 8, 74⟩,
  ⟨797, 529, 6, 8, 88⟩,
  ⟨797, 532, 6, 8, 90⟩,
  ⟨797, 533, 6, 8, 96⟩,
  ⟨797, 768, 6, 8, 74⟩,
  ⟨797, 769, 6, 8, 90⟩,
  ⟨797, 772, 6, 10, 90⟩,
  ⟨797, 773, 6, 10, 96⟩,
  ⟨797, 776, 4, 10, 86⟩,
  ⟨797, 777, 4, 10, 92⟩,
  ⟨797, 784, 6, 10, 90⟩,
  ⟨797, 785, 6, 10, 94⟩,
  ⟨797, 788, 4, 10, 96⟩,
  ⟨797, 789, 6, 10, 92⟩,
  ⟨798, 2, 6, 6, 44⟩,
  ⟨798, 4, 6, 6, 44⟩,
  ⟨798, 8, 6, 6, 44⟩,
  ⟨798, 10, 6, 8, 70⟩,
  ⟨798, 16, 6, 6, 44⟩,
  ⟨798, 18, 6, 6, 70⟩,
  ⟨798, 20, 6, 8, 70⟩,
  ⟨798, 256, 6, 6, 44⟩,
  ⟨798, 258, 6, 8, 70⟩,
  ⟨798, 260, 6, 8, 70⟩,
  ⟨798, 264, 6, 8, 70⟩,
  ⟨798, 266, 6, 8, 88⟩,
  ⟨798, 272, 6, 8, 70⟩,
  ⟨798, 274, 6, 8, 86⟩,
  ⟨798, 276, 6, 8, 88⟩,
  ⟨798, 512, 6, 6, 44⟩,
  ⟨798, 514, 6, 8, 70⟩,
  ⟨798, 516, 6, 8, 70⟩,
  ⟨798, 520, 6, 8, 70⟩,
  ⟨798, 522, 6, 8, 88⟩,
  ⟨798, 528, 6, 8, 70⟩,
  ⟨798, 530, 6, 8, 86⟩,
  ⟨798, 532, 6, 8, 88⟩,
  ⟨798, 768, 6, 8, 70⟩,
  ⟨798, 770, 6, 8, 88⟩,
  ⟨798, 772, 4, 10, 88⟩,
  ⟨798, 776, 4, 10, 88⟩,
  ⟨798, 778, 4, 10, 94⟩,
  ⟨798, 784, 6, 8, 88⟩,
  ⟨798, 786, 6, 10, 94⟩,
  ⟨798, 788, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange797Keys : erdos1011PriceS10A6L7EdgeRange797Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange797Domain 797 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange797Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange797Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange797 {R J : Nat}
    (hR : 797 ≤ R ∧ R < 799) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange797Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange797Keys erdos1011PriceS10A6L7EdgeRange797Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange797
