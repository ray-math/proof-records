import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range831Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range831Table : List Erdos1011PriceWitness := [
  ⟨831, 1, 4, 2, 44⟩,
  ⟨831, 2, 4, 4, 44⟩,
  ⟨831, 4, 4, 4, 44⟩,
  ⟨831, 5, 4, 4, 70⟩,
  ⟨831, 8, 4, 4, 44⟩,
  ⟨831, 9, 4, 4, 70⟩,
  ⟨831, 10, 4, 6, 70⟩,
  ⟨831, 16, 4, 4, 44⟩,
  ⟨831, 17, 4, 4, 70⟩,
  ⟨831, 18, 4, 6, 70⟩,
  ⟨831, 20, 4, 6, 70⟩,
  ⟨831, 21, 4, 6, 90⟩,
  ⟨831, 32, 4, 2, 44⟩,
  ⟨831, 33, 4, 4, 70⟩,
  ⟨831, 34, 4, 4, 70⟩,
  ⟨831, 36, 4, 4, 70⟩,
  ⟨831, 37, 4, 6, 90⟩,
  ⟨831, 40, 4, 4, 70⟩,
  ⟨831, 41, 4, 6, 90⟩,
  ⟨831, 42, 4, 6, 90⟩,
  ⟨831, 256, 4, 4, 44⟩,
  ⟨831, 257, 4, 4, 70⟩,
  ⟨831, 258, 4, 6, 70⟩,
  ⟨831, 260, 4, 6, 70⟩,
  ⟨831, 261, 4, 6, 90⟩,
  ⟨831, 264, 4, 6, 70⟩,
  ⟨831, 265, 4, 6, 90⟩,
  ⟨831, 266, 4, 8, 90⟩,
  ⟨831, 272, 4, 6, 70⟩,
  ⟨831, 273, 4, 6, 90⟩,
  ⟨831, 274, 3, 8, 90⟩,
  ⟨831, 276, 4, 8, 90⟩,
  ⟨831, 277, 3, 8, 102⟩,
  ⟨831, 288, 4, 4, 70⟩,
  ⟨831, 289, 4, 6, 90⟩,
  ⟨831, 290, 4, 6, 90⟩,
  ⟨831, 292, 4, 6, 90⟩,
  ⟨831, 293, 4, 8, 104⟩,
  ⟨831, 296, 4, 6, 90⟩,
  ⟨831, 297, 4, 8, 104⟩,
  ⟨831, 298, 3, 8, 102⟩,
  ⟨831, 512, 4, 4, 44⟩,
  ⟨831, 513, 4, 4, 70⟩,
  ⟨831, 514, 4, 6, 70⟩,
  ⟨831, 516, 4, 6, 70⟩,
  ⟨831, 517, 4, 6, 90⟩,
  ⟨831, 520, 4, 6, 70⟩,
  ⟨831, 521, 4, 6, 90⟩,
  ⟨831, 522, 4, 8, 90⟩,
  ⟨831, 528, 4, 6, 70⟩,
  ⟨831, 529, 4, 6, 90⟩,
  ⟨831, 530, 3, 8, 90⟩,
  ⟨831, 532, 4, 8, 90⟩,
  ⟨831, 533, 3, 8, 102⟩,
  ⟨831, 544, 4, 4, 70⟩,
  ⟨831, 545, 4, 6, 90⟩,
  ⟨831, 546, 4, 6, 90⟩,
  ⟨831, 548, 4, 6, 90⟩,
  ⟨831, 549, 4, 8, 104⟩,
  ⟨831, 552, 4, 6, 90⟩,
  ⟨831, 553, 4, 8, 104⟩,
  ⟨831, 554, 3, 8, 102⟩,
  ⟨831, 768, 4, 6, 70⟩,
  ⟨831, 769, 4, 6, 90⟩,
  ⟨831, 770, 3, 8, 88⟩,
  ⟨831, 772, 3, 8, 90⟩,
  ⟨831, 773, 3, 8, 100⟩,
  ⟨831, 776, 3, 8, 90⟩,
  ⟨831, 777, 3, 8, 100⟩,
  ⟨831, 778, 3, 8, 94⟩,
  ⟨831, 784, 3, 8, 88⟩,
  ⟨831, 785, 3, 8, 98⟩,
  ⟨831, 786, 3, 8, 92⟩,
  ⟨831, 788, 3, 8, 94⟩,
  ⟨831, 800, 4, 6, 90⟩,
  ⟨831, 801, 4, 8, 104⟩,
  ⟨831, 802, 3, 8, 98⟩,
  ⟨831, 804, 3, 8, 100⟩,
  ⟨831, 808, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range831Keys : erdos1011PriceS10A4L7Range831Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range831Domain 831 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range831Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range831Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range831 {R J : Nat}
    (hR : 831 ≤ R ∧ R < 832) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range831Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range831Keys erdos1011PriceS10A4L7Range831Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range831
