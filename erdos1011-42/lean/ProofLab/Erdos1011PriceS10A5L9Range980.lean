import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range980Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range980Table : List Erdos1011PriceWitness := [
  ⟨980, 4, 6, 4, 46⟩,
  ⟨980, 16, 6, 4, 44⟩,
  ⟨980, 20, 6, 4, 70⟩,
  ⟨980, 64, 6, 6, 46⟩,
  ⟨980, 68, 6, 6, 70⟩,
  ⟨980, 80, 6, 6, 70⟩,
  ⟨980, 84, 6, 6, 84⟩,
  ⟨980, 128, 6, 8, 44⟩,
  ⟨980, 132, 6, 8, 70⟩,
  ⟨980, 144, 6, 6, 70⟩,
  ⟨980, 148, 6, 8, 84⟩,
  ⟨980, 256, 6, 6, 46⟩,
  ⟨980, 260, 6, 6, 70⟩,
  ⟨980, 272, 6, 6, 70⟩,
  ⟨980, 276, 6, 6, 82⟩,
  ⟨980, 320, 6, 6, 72⟩,
  ⟨980, 324, 6, 6, 84⟩,
  ⟨980, 336, 6, 6, 86⟩,
  ⟨980, 340, 6, 8, 88⟩,
  ⟨980, 512, 6, 8, 44⟩,
  ⟨980, 516, 6, 8, 70⟩,
  ⟨980, 528, 6, 6, 70⟩,
  ⟨980, 532, 6, 8, 84⟩,
  ⟨980, 576, 6, 8, 70⟩,
  ⟨980, 580, 6, 8, 84⟩,
  ⟨980, 592, 6, 8, 84⟩,
  ⟨980, 596, 6, 8, 88⟩,
  ⟨980, 640, 4, 8, 68⟩,
  ⟨980, 644, 4, 8, 80⟩,
  ⟨980, 656, 4, 8, 80⟩,
  ⟨980, 660, 4, 8, 86⟩,
  ⟨980, 768, 6, 8, 70⟩,
  ⟨980, 772, 4, 8, 84⟩,
  ⟨980, 784, 6, 8, 84⟩,
  ⟨980, 788, 6, 8, 86⟩,
  ⟨980, 832, 4, 8, 84⟩,
  ⟨980, 836, 4, 8, 86⟩,
  ⟨980, 848, 4, 8, 90⟩,
  ⟨980, 852, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range980Keys : erdos1011PriceS10A5L9Range980Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range980Domain 980 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range980Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range980Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range980 {R J : Nat}
    (hR : 980 ≤ R ∧ R < 981) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range980Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range980Keys erdos1011PriceS10A5L9Range980Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range980
