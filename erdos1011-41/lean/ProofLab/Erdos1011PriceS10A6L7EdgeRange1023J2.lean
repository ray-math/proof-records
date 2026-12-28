import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1023J2Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (676 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1023J2Table : List Erdos1011PriceWitness := [
  ⟨1023, 676, 2, 6, 80⟩,
  ⟨1023, 677, 2, 8, 94⟩,
  ⟨1023, 680, 2, 8, 80⟩,
  ⟨1023, 681, 2, 8, 94⟩,
  ⟨1023, 682, 2, 8, 94⟩,
  ⟨1023, 704, 2, 6, 60⟩,
  ⟨1023, 706, 2, 8, 80⟩,
  ⟨1023, 708, 2, 6, 80⟩,
  ⟨1023, 712, 2, 6, 80⟩,
  ⟨1023, 714, 2, 8, 94⟩,
  ⟨1023, 720, 2, 8, 80⟩,
  ⟨1023, 722, 2, 8, 94⟩,
  ⟨1023, 724, 2, 8, 94⟩,
  ⟨1023, 768, 2, 4, 40⟩,
  ⟨1023, 769, 2, 6, 60⟩,
  ⟨1023, 770, 2, 6, 60⟩,
  ⟨1023, 772, 2, 6, 60⟩,
  ⟨1023, 773, 2, 8, 80⟩,
  ⟨1023, 776, 2, 6, 60⟩,
  ⟨1023, 777, 2, 6, 80⟩,
  ⟨1023, 778, 2, 8, 80⟩,
  ⟨1023, 784, 2, 6, 60⟩,
  ⟨1023, 785, 2, 6, 80⟩,
  ⟨1023, 786, 2, 6, 80⟩,
  ⟨1023, 788, 2, 8, 80⟩,
  ⟨1023, 789, 2, 8, 94⟩,
  ⟨1023, 800, 2, 6, 60⟩,
  ⟨1023, 801, 2, 8, 80⟩,
  ⟨1023, 802, 2, 6, 80⟩,
  ⟨1023, 804, 2, 6, 80⟩,
  ⟨1023, 805, 2, 8, 94⟩,
  ⟨1023, 808, 2, 8, 80⟩,
  ⟨1023, 809, 2, 8, 94⟩,
  ⟨1023, 810, 2, 8, 94⟩,
  ⟨1023, 832, 2, 6, 60⟩,
  ⟨1023, 834, 2, 8, 80⟩,
  ⟨1023, 836, 2, 6, 80⟩,
  ⟨1023, 840, 2, 6, 80⟩,
  ⟨1023, 842, 2, 8, 94⟩,
  ⟨1023, 848, 2, 8, 80⟩,
  ⟨1023, 850, 2, 8, 94⟩,
  ⟨1023, 852, 2, 8, 94⟩,
  ⟨1023, 896, 2, 6, 60⟩,
  ⟨1023, 897, 2, 8, 80⟩,
  ⟨1023, 898, 2, 8, 80⟩,
  ⟨1023, 900, 2, 8, 80⟩,
  ⟨1023, 901, 2, 8, 96⟩,
  ⟨1023, 904, 2, 8, 80⟩,
  ⟨1023, 905, 2, 8, 94⟩,
  ⟨1023, 906, 2, 8, 96⟩,
  ⟨1023, 912, 2, 8, 80⟩,
  ⟨1023, 913, 2, 8, 94⟩,
  ⟨1023, 914, 2, 8, 94⟩,
  ⟨1023, 916, 2, 8, 96⟩,
  ⟨1023, 917, 1, 10, 108⟩,
  ⟨1023, 928, 2, 8, 80⟩,
  ⟨1023, 929, 2, 8, 96⟩,
  ⟨1023, 930, 2, 8, 94⟩,
  ⟨1023, 932, 2, 8, 94⟩,
  ⟨1023, 933, 1, 10, 108⟩,
  ⟨1023, 936, 2, 8, 96⟩,
  ⟨1023, 937, 1, 10, 108⟩,
  ⟨1023, 938, 1, 10, 108⟩,
  ⟨1023, 960, 2, 8, 80⟩,
  ⟨1023, 962, 2, 8, 96⟩,
  ⟨1023, 964, 2, 8, 94⟩,
  ⟨1023, 968, 2, 8, 94⟩,
  ⟨1023, 970, 1, 10, 108⟩,
  ⟨1023, 976, 2, 8, 96⟩,
  ⟨1023, 978, 1, 10, 108⟩,
  ⟨1023, 980, 1, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange1023J2Keys : erdos1011PriceS10A6L7EdgeRange1023J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1023J2Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1023J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1023J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1023J2 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 676 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1023J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1023J2Keys erdos1011PriceS10A6L7EdgeRange1023J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1023J2
