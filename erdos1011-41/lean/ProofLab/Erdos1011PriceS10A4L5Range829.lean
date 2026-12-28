import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range829Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range829Table : List Erdos1011PriceWitness := [
  ⟨829, 1, 6, 4, 52⟩,
  ⟨829, 4, 6, 4, 52⟩,
  ⟨829, 5, 6, 6, 84⟩,
  ⟨829, 8, 6, 6, 52⟩,
  ⟨829, 9, 6, 6, 84⟩,
  ⟨829, 16, 6, 6, 52⟩,
  ⟨829, 20, 6, 6, 84⟩,
  ⟨829, 32, 6, 6, 52⟩,
  ⟨829, 33, 6, 6, 84⟩,
  ⟨829, 36, 6, 6, 84⟩,
  ⟨829, 37, 6, 8, 104⟩,
  ⟨829, 40, 6, 8, 82⟩,
  ⟨829, 41, 6, 8, 102⟩,
  ⟨829, 48, 6, 8, 82⟩,
  ⟨829, 52, 6, 8, 102⟩,
  ⟨829, 256, 6, 6, 52⟩,
  ⟨829, 257, 6, 6, 84⟩,
  ⟨829, 260, 6, 6, 84⟩,
  ⟨829, 261, 6, 8, 104⟩,
  ⟨829, 264, 6, 8, 82⟩,
  ⟨829, 265, 6, 8, 102⟩,
  ⟨829, 272, 6, 8, 82⟩,
  ⟨829, 276, 6, 8, 102⟩,
  ⟨829, 288, 6, 8, 82⟩,
  ⟨829, 289, 6, 8, 102⟩,
  ⟨829, 292, 6, 8, 102⟩,
  ⟨829, 293, 4, 8, 110⟩,
  ⟨829, 296, 4, 8, 96⟩,
  ⟨829, 297, 4, 8, 102⟩,
  ⟨829, 304, 4, 8, 96⟩,
  ⟨829, 308, 4, 8, 102⟩,
  ⟨829, 512, 6, 6, 52⟩,
  ⟨829, 513, 6, 6, 84⟩,
  ⟨829, 516, 6, 6, 84⟩,
  ⟨829, 517, 6, 8, 104⟩,
  ⟨829, 520, 6, 8, 82⟩,
  ⟨829, 521, 6, 8, 102⟩,
  ⟨829, 528, 6, 8, 82⟩,
  ⟨829, 532, 6, 8, 102⟩,
  ⟨829, 544, 6, 8, 82⟩,
  ⟨829, 545, 6, 8, 102⟩,
  ⟨829, 548, 6, 8, 102⟩,
  ⟨829, 549, 4, 8, 110⟩,
  ⟨829, 552, 4, 8, 96⟩,
  ⟨829, 553, 4, 8, 102⟩,
  ⟨829, 560, 4, 8, 96⟩,
  ⟨829, 564, 4, 8, 102⟩,
  ⟨829, 768, 6, 8, 82⟩,
  ⟨829, 769, 6, 8, 102⟩,
  ⟨829, 772, 6, 8, 102⟩,
  ⟨829, 773, 4, 8, 110⟩,
  ⟨829, 776, 4, 8, 96⟩,
  ⟨829, 777, 4, 8, 102⟩,
  ⟨829, 784, 4, 8, 96⟩,
  ⟨829, 788, 4, 8, 102⟩,
  ⟨829, 800, 4, 8, 96⟩,
  ⟨829, 801, 4, 8, 102⟩,
  ⟨829, 804, 4, 8, 102⟩,
  ⟨829, 808, 4, 8, 94⟩,
  ⟨829, 816, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range829Keys : erdos1011PriceS10A4L5Range829Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range829Domain 829 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range829Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range829Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range829 {R J : Nat}
    (hR : 829 ≤ R ∧ R < 830) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range829Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range829Keys erdos1011PriceS10A4L5Range829Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range829
