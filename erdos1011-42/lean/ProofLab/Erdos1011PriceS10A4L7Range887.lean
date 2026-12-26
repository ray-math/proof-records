import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range887Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range887Table : List Erdos1011PriceWitness := [
  ⟨887, 1, 4, 4, 44⟩,
  ⟨887, 2, 4, 4, 44⟩,
  ⟨887, 4, 4, 2, 44⟩,
  ⟨887, 5, 4, 4, 70⟩,
  ⟨887, 16, 4, 2, 44⟩,
  ⟨887, 17, 4, 4, 70⟩,
  ⟨887, 18, 4, 4, 70⟩,
  ⟨887, 20, 4, 4, 70⟩,
  ⟨887, 21, 4, 6, 90⟩,
  ⟨887, 32, 4, 4, 44⟩,
  ⟨887, 33, 4, 6, 70⟩,
  ⟨887, 34, 4, 6, 70⟩,
  ⟨887, 36, 4, 4, 70⟩,
  ⟨887, 37, 4, 6, 90⟩,
  ⟨887, 64, 4, 4, 44⟩,
  ⟨887, 66, 4, 6, 70⟩,
  ⟨887, 68, 4, 4, 70⟩,
  ⟨887, 80, 4, 4, 70⟩,
  ⟨887, 82, 4, 6, 90⟩,
  ⟨887, 84, 4, 6, 90⟩,
  ⟨887, 256, 4, 4, 44⟩,
  ⟨887, 257, 4, 6, 70⟩,
  ⟨887, 258, 4, 6, 70⟩,
  ⟨887, 260, 4, 4, 70⟩,
  ⟨887, 261, 4, 6, 90⟩,
  ⟨887, 272, 4, 4, 70⟩,
  ⟨887, 273, 4, 6, 90⟩,
  ⟨887, 274, 4, 6, 90⟩,
  ⟨887, 276, 4, 6, 90⟩,
  ⟨887, 277, 4, 8, 104⟩,
  ⟨887, 288, 4, 6, 70⟩,
  ⟨887, 289, 4, 8, 90⟩,
  ⟨887, 290, 3, 8, 90⟩,
  ⟨887, 292, 4, 6, 90⟩,
  ⟨887, 293, 3, 8, 102⟩,
  ⟨887, 320, 4, 6, 70⟩,
  ⟨887, 322, 4, 8, 90⟩,
  ⟨887, 324, 4, 6, 90⟩,
  ⟨887, 336, 4, 6, 90⟩,
  ⟨887, 338, 3, 8, 102⟩,
  ⟨887, 340, 4, 8, 104⟩,
  ⟨887, 512, 4, 4, 44⟩,
  ⟨887, 513, 4, 6, 70⟩,
  ⟨887, 514, 4, 6, 70⟩,
  ⟨887, 516, 4, 4, 70⟩,
  ⟨887, 517, 4, 6, 90⟩,
  ⟨887, 528, 4, 4, 70⟩,
  ⟨887, 529, 4, 6, 90⟩,
  ⟨887, 530, 4, 6, 90⟩,
  ⟨887, 532, 4, 6, 90⟩,
  ⟨887, 533, 4, 8, 104⟩,
  ⟨887, 544, 4, 6, 70⟩,
  ⟨887, 545, 4, 8, 90⟩,
  ⟨887, 546, 3, 8, 90⟩,
  ⟨887, 548, 4, 6, 90⟩,
  ⟨887, 549, 3, 8, 102⟩,
  ⟨887, 576, 4, 6, 70⟩,
  ⟨887, 578, 4, 8, 90⟩,
  ⟨887, 580, 4, 6, 90⟩,
  ⟨887, 592, 4, 6, 90⟩,
  ⟨887, 594, 3, 8, 102⟩,
  ⟨887, 596, 4, 8, 104⟩,
  ⟨887, 768, 4, 6, 70⟩,
  ⟨887, 769, 3, 8, 90⟩,
  ⟨887, 770, 3, 8, 88⟩,
  ⟨887, 772, 4, 6, 90⟩,
  ⟨887, 773, 3, 8, 100⟩,
  ⟨887, 784, 4, 6, 90⟩,
  ⟨887, 785, 3, 8, 100⟩,
  ⟨887, 786, 3, 8, 98⟩,
  ⟨887, 788, 4, 8, 104⟩,
  ⟨887, 800, 3, 8, 88⟩,
  ⟨887, 801, 3, 8, 94⟩,
  ⟨887, 802, 3, 8, 92⟩,
  ⟨887, 804, 3, 8, 98⟩,
  ⟨887, 832, 3, 8, 90⟩,
  ⟨887, 834, 3, 8, 94⟩,
  ⟨887, 836, 3, 8, 100⟩,
  ⟨887, 848, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range887Keys : erdos1011PriceS10A4L7Range887Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range887Domain 887 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range887Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range887Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range887 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range887Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range887Keys erdos1011PriceS10A4L7Range887Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range887
