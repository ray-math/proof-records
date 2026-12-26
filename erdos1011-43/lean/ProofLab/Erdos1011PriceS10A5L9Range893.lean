import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range893Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range893Table : List Erdos1011PriceWitness := [
  ⟨893, 1, 4, 2, 40⟩,
  ⟨893, 4, 4, 2, 40⟩,
  ⟨893, 5, 4, 4, 66⟩,
  ⟨893, 8, 4, 4, 40⟩,
  ⟨893, 9, 4, 4, 66⟩,
  ⟨893, 16, 4, 4, 40⟩,
  ⟨893, 17, 4, 4, 66⟩,
  ⟨893, 20, 4, 4, 66⟩,
  ⟨893, 21, 4, 6, 86⟩,
  ⟨893, 32, 4, 4, 40⟩,
  ⟨893, 33, 4, 4, 66⟩,
  ⟨893, 36, 4, 4, 66⟩,
  ⟨893, 37, 4, 6, 86⟩,
  ⟨893, 40, 4, 6, 66⟩,
  ⟨893, 41, 3, 7, 83⟩,
  ⟨893, 64, 4, 2, 40⟩,
  ⟨893, 65, 4, 4, 64⟩,
  ⟨893, 68, 4, 4, 64⟩,
  ⟨893, 69, 4, 4, 84⟩,
  ⟨893, 72, 4, 4, 66⟩,
  ⟨893, 73, 3, 6, 84⟩,
  ⟨893, 80, 4, 4, 66⟩,
  ⟨893, 81, 4, 6, 84⟩,
  ⟨893, 84, 4, 6, 84⟩,
  ⟨893, 85, 4, 6, 98⟩,
  ⟨893, 256, 4, 2, 40⟩,
  ⟨893, 260, 4, 4, 64⟩,
  ⟨893, 264, 4, 4, 66⟩,
  ⟨893, 272, 4, 4, 66⟩,
  ⟨893, 276, 4, 6, 84⟩,
  ⟨893, 288, 4, 4, 66⟩,
  ⟨893, 292, 3, 6, 84⟩,
  ⟨893, 296, 3, 7, 83⟩,
  ⟨893, 320, 4, 4, 66⟩,
  ⟨893, 324, 4, 4, 84⟩,
  ⟨893, 328, 4, 6, 86⟩,
  ⟨893, 336, 4, 6, 86⟩,
  ⟨893, 340, 4, 6, 98⟩,
  ⟨893, 512, 4, 4, 40⟩,
  ⟨893, 513, 4, 4, 66⟩,
  ⟨893, 516, 4, 4, 66⟩,
  ⟨893, 517, 3, 6, 86⟩,
  ⟨893, 520, 3, 6, 65⟩,
  ⟨893, 521, 3, 7, 81⟩,
  ⟨893, 528, 3, 6, 66⟩,
  ⟨893, 529, 3, 6, 83⟩,
  ⟨893, 532, 3, 6, 83⟩,
  ⟨893, 533, 3, 8, 96⟩,
  ⟨893, 544, 3, 6, 65⟩,
  ⟨893, 545, 3, 7, 81⟩,
  ⟨893, 548, 3, 7, 81⟩,
  ⟨893, 549, 3, 8, 94⟩,
  ⟨893, 552, 3, 8, 80⟩,
  ⟨893, 553, 2, 8, 92⟩,
  ⟨893, 576, 4, 4, 66⟩,
  ⟨893, 577, 3, 6, 82⟩,
  ⟨893, 580, 3, 6, 82⟩,
  ⟨893, 581, 3, 7, 96⟩,
  ⟨893, 584, 3, 7, 81⟩,
  ⟨893, 585, 2, 8, 92⟩,
  ⟨893, 592, 3, 6, 83⟩,
  ⟨893, 593, 3, 7, 94⟩,
  ⟨893, 596, 3, 7, 94⟩,
  ⟨893, 597, 3, 8, 102⟩,
  ⟨893, 768, 4, 4, 66⟩,
  ⟨893, 772, 3, 6, 82⟩,
  ⟨893, 776, 3, 7, 81⟩,
  ⟨893, 784, 3, 6, 83⟩,
  ⟨893, 788, 3, 7, 94⟩,
  ⟨893, 800, 3, 7, 81⟩,
  ⟨893, 804, 2, 8, 92⟩,
  ⟨893, 808, 2, 8, 92⟩,
  ⟨893, 832, 3, 6, 86⟩,
  ⟨893, 836, 3, 7, 96⟩,
  ⟨893, 840, 3, 8, 94⟩,
  ⟨893, 848, 3, 8, 96⟩,
  ⟨893, 852, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range893Keys : erdos1011PriceS10A5L9Range893Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range893Domain 893 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range893Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range893Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range893 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range893Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range893Keys erdos1011PriceS10A5L9Range893Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range893
