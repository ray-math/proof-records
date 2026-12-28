import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1020Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1020Table : List Erdos1011PriceWitness := [
  ⟨1020, 4, 4, 2, 32⟩,
  ⟨1020, 8, 4, 4, 32⟩,
  ⟨1020, 16, 4, 4, 32⟩,
  ⟨1020, 20, 3, 5, 58⟩,
  ⟨1020, 32, 4, 4, 32⟩,
  ⟨1020, 36, 3, 5, 58⟩,
  ⟨1020, 40, 3, 5, 58⟩,
  ⟨1020, 64, 4, 4, 32⟩,
  ⟨1020, 68, 3, 5, 58⟩,
  ⟨1020, 72, 3, 5, 58⟩,
  ⟨1020, 80, 3, 5, 58⟩,
  ⟨1020, 84, 3, 6, 75⟩,
  ⟨1020, 128, 4, 4, 32⟩,
  ⟨1020, 132, 3, 5, 58⟩,
  ⟨1020, 136, 3, 5, 58⟩,
  ⟨1020, 144, 3, 5, 58⟩,
  ⟨1020, 148, 3, 6, 75⟩,
  ⟨1020, 160, 3, 5, 58⟩,
  ⟨1020, 164, 3, 6, 75⟩,
  ⟨1020, 168, 3, 7, 76⟩,
  ⟨1020, 256, 4, 2, 32⟩,
  ⟨1020, 260, 3, 4, 56⟩,
  ⟨1020, 264, 3, 5, 58⟩,
  ⟨1020, 272, 3, 5, 58⟩,
  ⟨1020, 276, 3, 5, 73⟩,
  ⟨1020, 288, 3, 5, 58⟩,
  ⟨1020, 292, 3, 5, 73⟩,
  ⟨1020, 296, 3, 6, 75⟩,
  ⟨1020, 320, 3, 5, 58⟩,
  ⟨1020, 324, 3, 5, 73⟩,
  ⟨1020, 328, 3, 6, 75⟩,
  ⟨1020, 336, 3, 6, 75⟩,
  ⟨1020, 340, 3, 7, 87⟩,
  ⟨1020, 512, 4, 4, 32⟩,
  ⟨1020, 516, 3, 5, 58⟩,
  ⟨1020, 520, 3, 5, 58⟩,
  ⟨1020, 528, 3, 5, 58⟩,
  ⟨1020, 532, 3, 6, 76⟩,
  ⟨1020, 544, 3, 5, 58⟩,
  ⟨1020, 548, 3, 6, 75⟩,
  ⟨1020, 552, 3, 7, 76⟩,
  ⟨1020, 576, 3, 5, 58⟩,
  ⟨1020, 580, 3, 6, 75⟩,
  ⟨1020, 584, 3, 6, 76⟩,
  ⟨1020, 592, 3, 7, 76⟩,
  ⟨1020, 596, 3, 8, 89⟩,
  ⟨1020, 640, 3, 5, 58⟩,
  ⟨1020, 644, 3, 6, 76⟩,
  ⟨1020, 648, 3, 7, 76⟩,
  ⟨1020, 656, 3, 6, 76⟩,
  ⟨1020, 660, 3, 8, 89⟩,
  ⟨1020, 672, 3, 7, 76⟩,
  ⟨1020, 676, 3, 8, 89⟩,
  ⟨1020, 680, 3, 8, 90⟩,
  ⟨1020, 768, 3, 5, 58⟩,
  ⟨1020, 772, 3, 5, 73⟩,
  ⟨1020, 776, 3, 6, 76⟩,
  ⟨1020, 784, 3, 6, 75⟩,
  ⟨1020, 788, 3, 7, 87⟩,
  ⟨1020, 800, 3, 6, 75⟩,
  ⟨1020, 804, 3, 7, 87⟩,
  ⟨1020, 808, 3, 8, 89⟩,
  ⟨1020, 832, 3, 6, 76⟩,
  ⟨1020, 836, 3, 7, 87⟩,
  ⟨1020, 840, 3, 8, 89⟩,
  ⟨1020, 848, 3, 8, 89⟩,
  ⟨1020, 852, 3, 8, 97⟩]

theorem erdos1011PriceS10A5L9Range1020Keys : erdos1011PriceS10A5L9Range1020Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1020Domain 1020 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1020Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1020Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1020 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1020Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1020Keys erdos1011PriceS10A5L9Range1020Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1020
