import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range887J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 581))
def erdos1011PriceS10A4L5Range887J0Table : List Erdos1011PriceWitness := [
  ⟨887, 1, 4, 4, 44⟩,
  ⟨887, 2, 4, 4, 44⟩,
  ⟨887, 4, 4, 2, 44⟩,
  ⟨887, 5, 4, 4, 70⟩,
  ⟨887, 16, 4, 2, 44⟩,
  ⟨887, 18, 4, 4, 70⟩,
  ⟨887, 20, 4, 4, 70⟩,
  ⟨887, 32, 4, 4, 44⟩,
  ⟨887, 33, 4, 6, 70⟩,
  ⟨887, 34, 4, 6, 70⟩,
  ⟨887, 36, 4, 4, 70⟩,
  ⟨887, 37, 4, 6, 90⟩,
  ⟨887, 48, 4, 4, 70⟩,
  ⟨887, 50, 4, 6, 90⟩,
  ⟨887, 52, 4, 6, 90⟩,
  ⟨887, 64, 4, 4, 44⟩,
  ⟨887, 65, 4, 6, 70⟩,
  ⟨887, 66, 4, 6, 70⟩,
  ⟨887, 68, 4, 4, 70⟩,
  ⟨887, 69, 4, 6, 90⟩,
  ⟨887, 80, 4, 4, 70⟩,
  ⟨887, 82, 4, 6, 90⟩,
  ⟨887, 84, 4, 6, 90⟩,
  ⟨887, 96, 4, 6, 70⟩,
  ⟨887, 97, 4, 8, 90⟩,
  ⟨887, 98, 4, 8, 90⟩,
  ⟨887, 100, 4, 6, 90⟩,
  ⟨887, 101, 3, 8, 102⟩,
  ⟨887, 112, 4, 6, 90⟩,
  ⟨887, 114, 3, 8, 102⟩,
  ⟨887, 116, 4, 8, 104⟩,
  ⟨887, 256, 4, 4, 44⟩,
  ⟨887, 257, 4, 6, 70⟩,
  ⟨887, 258, 4, 6, 70⟩,
  ⟨887, 260, 4, 4, 70⟩,
  ⟨887, 261, 4, 6, 90⟩,
  ⟨887, 272, 4, 4, 70⟩,
  ⟨887, 274, 4, 6, 90⟩,
  ⟨887, 276, 4, 6, 90⟩,
  ⟨887, 288, 4, 6, 70⟩,
  ⟨887, 289, 4, 8, 90⟩,
  ⟨887, 290, 4, 8, 90⟩,
  ⟨887, 292, 4, 6, 90⟩,
  ⟨887, 293, 3, 8, 102⟩,
  ⟨887, 304, 4, 6, 90⟩,
  ⟨887, 306, 3, 8, 102⟩,
  ⟨887, 308, 4, 8, 104⟩,
  ⟨887, 320, 4, 6, 70⟩,
  ⟨887, 321, 4, 8, 90⟩,
  ⟨887, 322, 4, 8, 90⟩,
  ⟨887, 324, 4, 6, 90⟩,
  ⟨887, 325, 3, 8, 102⟩,
  ⟨887, 336, 4, 6, 90⟩,
  ⟨887, 338, 3, 8, 102⟩,
  ⟨887, 340, 4, 8, 104⟩,
  ⟨887, 352, 3, 8, 90⟩,
  ⟨887, 353, 3, 8, 94⟩,
  ⟨887, 354, 3, 8, 94⟩,
  ⟨887, 356, 3, 8, 100⟩,
  ⟨887, 368, 3, 8, 100⟩,
  ⟨887, 512, 4, 4, 44⟩,
  ⟨887, 513, 4, 6, 70⟩,
  ⟨887, 514, 4, 6, 70⟩,
  ⟨887, 516, 4, 4, 70⟩,
  ⟨887, 517, 4, 6, 90⟩,
  ⟨887, 528, 4, 4, 70⟩,
  ⟨887, 530, 4, 6, 90⟩,
  ⟨887, 532, 4, 6, 90⟩,
  ⟨887, 544, 4, 6, 70⟩,
  ⟨887, 545, 4, 8, 90⟩,
  ⟨887, 546, 4, 8, 90⟩,
  ⟨887, 548, 4, 6, 90⟩,
  ⟨887, 549, 3, 8, 102⟩,
  ⟨887, 560, 4, 6, 90⟩,
  ⟨887, 562, 3, 8, 102⟩,
  ⟨887, 564, 4, 8, 104⟩,
  ⟨887, 576, 4, 6, 70⟩,
  ⟨887, 577, 4, 8, 90⟩,
  ⟨887, 578, 4, 8, 90⟩,
  ⟨887, 580, 4, 6, 90⟩]

theorem erdos1011PriceS10A4L5Range887J0Keys : erdos1011PriceS10A4L5Range887J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range887J0Domain 887 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range887J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range887J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range887J0 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 581)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range887J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range887J0Keys erdos1011PriceS10A4L5Range887J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range887J0
