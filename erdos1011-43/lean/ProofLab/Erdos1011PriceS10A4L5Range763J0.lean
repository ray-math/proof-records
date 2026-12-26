import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range763J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 585))
def erdos1011PriceS10A4L5Range763J0Table : List Erdos1011PriceWitness := [
  ⟨763, 1, 4, 4, 44⟩,
  ⟨763, 2, 4, 2, 44⟩,
  ⟨763, 8, 4, 2, 44⟩,
  ⟨763, 9, 4, 4, 70⟩,
  ⟨763, 10, 4, 4, 70⟩,
  ⟨763, 16, 4, 4, 44⟩,
  ⟨763, 18, 4, 4, 70⟩,
  ⟨763, 32, 4, 4, 44⟩,
  ⟨763, 33, 4, 6, 70⟩,
  ⟨763, 34, 4, 4, 70⟩,
  ⟨763, 40, 4, 4, 70⟩,
  ⟨763, 41, 4, 6, 90⟩,
  ⟨763, 42, 4, 6, 90⟩,
  ⟨763, 48, 4, 6, 70⟩,
  ⟨763, 50, 4, 6, 90⟩,
  ⟨763, 64, 4, 4, 44⟩,
  ⟨763, 65, 4, 6, 70⟩,
  ⟨763, 66, 4, 4, 70⟩,
  ⟨763, 72, 4, 4, 70⟩,
  ⟨763, 73, 4, 6, 90⟩,
  ⟨763, 74, 4, 6, 90⟩,
  ⟨763, 80, 4, 6, 70⟩,
  ⟨763, 82, 4, 6, 90⟩,
  ⟨763, 96, 4, 6, 70⟩,
  ⟨763, 97, 4, 8, 90⟩,
  ⟨763, 98, 4, 6, 90⟩,
  ⟨763, 104, 4, 6, 90⟩,
  ⟨763, 105, 3, 8, 102⟩,
  ⟨763, 106, 4, 8, 104⟩,
  ⟨763, 112, 4, 8, 90⟩,
  ⟨763, 114, 3, 8, 102⟩,
  ⟨763, 128, 4, 4, 44⟩,
  ⟨763, 129, 4, 6, 70⟩,
  ⟨763, 130, 4, 4, 70⟩,
  ⟨763, 136, 4, 4, 70⟩,
  ⟨763, 137, 4, 6, 90⟩,
  ⟨763, 138, 4, 6, 90⟩,
  ⟨763, 144, 4, 6, 70⟩,
  ⟨763, 146, 4, 6, 90⟩,
  ⟨763, 160, 4, 6, 70⟩,
  ⟨763, 161, 4, 8, 90⟩,
  ⟨763, 162, 4, 6, 90⟩,
  ⟨763, 168, 4, 6, 90⟩,
  ⟨763, 169, 3, 8, 102⟩,
  ⟨763, 170, 4, 8, 104⟩,
  ⟨763, 176, 4, 8, 90⟩,
  ⟨763, 178, 3, 8, 102⟩,
  ⟨763, 192, 4, 6, 70⟩,
  ⟨763, 193, 4, 8, 90⟩,
  ⟨763, 194, 4, 6, 90⟩,
  ⟨763, 200, 4, 6, 90⟩,
  ⟨763, 201, 3, 8, 102⟩,
  ⟨763, 202, 4, 8, 104⟩,
  ⟨763, 208, 4, 8, 90⟩,
  ⟨763, 210, 3, 8, 102⟩,
  ⟨763, 224, 3, 8, 90⟩,
  ⟨763, 225, 3, 8, 94⟩,
  ⟨763, 226, 3, 8, 100⟩,
  ⟨763, 232, 3, 8, 100⟩,
  ⟨763, 240, 3, 8, 94⟩,
  ⟨763, 512, 4, 4, 44⟩,
  ⟨763, 513, 4, 6, 70⟩,
  ⟨763, 514, 4, 4, 70⟩,
  ⟨763, 520, 4, 4, 70⟩,
  ⟨763, 521, 4, 6, 90⟩,
  ⟨763, 522, 4, 6, 90⟩,
  ⟨763, 528, 4, 6, 70⟩,
  ⟨763, 530, 4, 6, 90⟩,
  ⟨763, 544, 4, 6, 70⟩,
  ⟨763, 545, 4, 8, 90⟩,
  ⟨763, 546, 4, 6, 90⟩,
  ⟨763, 552, 4, 6, 90⟩,
  ⟨763, 553, 3, 8, 102⟩,
  ⟨763, 554, 4, 8, 104⟩,
  ⟨763, 560, 4, 8, 90⟩,
  ⟨763, 562, 3, 8, 102⟩,
  ⟨763, 576, 4, 6, 70⟩,
  ⟨763, 577, 4, 8, 90⟩,
  ⟨763, 578, 4, 6, 90⟩,
  ⟨763, 584, 4, 6, 90⟩]

theorem erdos1011PriceS10A4L5Range763J0Keys : erdos1011PriceS10A4L5Range763J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range763J0Domain 763 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range763J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range763J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range763J0 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 585)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range763J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range763J0Keys erdos1011PriceS10A4L5Range763J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range763J0
