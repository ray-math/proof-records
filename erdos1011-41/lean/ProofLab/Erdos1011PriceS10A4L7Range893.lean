import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range893Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range893Table : List Erdos1011PriceWitness := [
  ⟨893, 1, 4, 2, 44⟩,
  ⟨893, 4, 4, 2, 44⟩,
  ⟨893, 5, 4, 4, 70⟩,
  ⟨893, 8, 4, 4, 44⟩,
  ⟨893, 9, 4, 4, 70⟩,
  ⟨893, 16, 4, 4, 44⟩,
  ⟨893, 17, 4, 4, 70⟩,
  ⟨893, 20, 4, 4, 70⟩,
  ⟨893, 21, 4, 6, 90⟩,
  ⟨893, 32, 4, 4, 44⟩,
  ⟨893, 33, 4, 4, 70⟩,
  ⟨893, 36, 4, 4, 70⟩,
  ⟨893, 37, 4, 6, 90⟩,
  ⟨893, 40, 4, 6, 70⟩,
  ⟨893, 41, 4, 6, 90⟩,
  ⟨893, 64, 4, 4, 44⟩,
  ⟨893, 68, 4, 4, 70⟩,
  ⟨893, 72, 4, 6, 70⟩,
  ⟨893, 80, 4, 6, 70⟩,
  ⟨893, 84, 4, 6, 90⟩,
  ⟨893, 256, 4, 4, 44⟩,
  ⟨893, 257, 4, 4, 70⟩,
  ⟨893, 260, 4, 4, 70⟩,
  ⟨893, 261, 4, 6, 90⟩,
  ⟨893, 264, 4, 6, 70⟩,
  ⟨893, 265, 4, 6, 90⟩,
  ⟨893, 272, 4, 6, 70⟩,
  ⟨893, 273, 4, 6, 90⟩,
  ⟨893, 276, 4, 6, 90⟩,
  ⟨893, 277, 4, 8, 104⟩,
  ⟨893, 288, 4, 6, 70⟩,
  ⟨893, 289, 4, 6, 90⟩,
  ⟨893, 292, 4, 6, 90⟩,
  ⟨893, 293, 4, 8, 104⟩,
  ⟨893, 296, 4, 8, 90⟩,
  ⟨893, 297, 3, 8, 102⟩,
  ⟨893, 320, 4, 6, 70⟩,
  ⟨893, 324, 4, 6, 90⟩,
  ⟨893, 328, 3, 8, 90⟩,
  ⟨893, 336, 4, 8, 90⟩,
  ⟨893, 340, 3, 8, 102⟩,
  ⟨893, 512, 4, 4, 44⟩,
  ⟨893, 513, 4, 4, 70⟩,
  ⟨893, 516, 4, 4, 70⟩,
  ⟨893, 517, 4, 6, 90⟩,
  ⟨893, 520, 4, 6, 70⟩,
  ⟨893, 521, 4, 6, 90⟩,
  ⟨893, 528, 4, 6, 70⟩,
  ⟨893, 529, 4, 6, 90⟩,
  ⟨893, 532, 4, 6, 90⟩,
  ⟨893, 533, 4, 8, 104⟩,
  ⟨893, 544, 4, 6, 70⟩,
  ⟨893, 545, 4, 6, 90⟩,
  ⟨893, 548, 4, 6, 90⟩,
  ⟨893, 549, 4, 8, 104⟩,
  ⟨893, 552, 4, 8, 90⟩,
  ⟨893, 553, 3, 8, 102⟩,
  ⟨893, 576, 4, 6, 70⟩,
  ⟨893, 580, 4, 6, 90⟩,
  ⟨893, 584, 3, 8, 90⟩,
  ⟨893, 592, 4, 8, 90⟩,
  ⟨893, 596, 3, 8, 102⟩,
  ⟨893, 768, 4, 6, 70⟩,
  ⟨893, 769, 4, 6, 90⟩,
  ⟨893, 772, 4, 6, 90⟩,
  ⟨893, 773, 4, 8, 104⟩,
  ⟨893, 776, 3, 8, 88⟩,
  ⟨893, 777, 3, 8, 98⟩,
  ⟨893, 784, 3, 8, 90⟩,
  ⟨893, 785, 3, 8, 100⟩,
  ⟨893, 788, 3, 8, 100⟩,
  ⟨893, 800, 3, 8, 90⟩,
  ⟨893, 801, 3, 8, 100⟩,
  ⟨893, 804, 3, 8, 100⟩,
  ⟨893, 808, 3, 8, 94⟩,
  ⟨893, 832, 3, 8, 88⟩,
  ⟨893, 836, 3, 8, 98⟩,
  ⟨893, 840, 3, 8, 92⟩,
  ⟨893, 848, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range893Keys : erdos1011PriceS10A4L7Range893Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range893Domain 893 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range893Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range893Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range893 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range893Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range893Keys erdos1011PriceS10A4L7Range893Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range893
