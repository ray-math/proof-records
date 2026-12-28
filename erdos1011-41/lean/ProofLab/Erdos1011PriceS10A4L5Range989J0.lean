import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range989J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 648))
def erdos1011PriceS10A4L5Range989J0Table : List Erdos1011PriceWitness := [
  ⟨989, 1, 4, 2, 44⟩,
  ⟨989, 4, 4, 2, 44⟩,
  ⟨989, 5, 4, 4, 70⟩,
  ⟨989, 8, 4, 4, 44⟩,
  ⟨989, 9, 4, 4, 70⟩,
  ⟨989, 16, 4, 4, 44⟩,
  ⟨989, 20, 4, 4, 70⟩,
  ⟨989, 64, 4, 4, 44⟩,
  ⟨989, 65, 4, 4, 70⟩,
  ⟨989, 68, 4, 4, 70⟩,
  ⟨989, 69, 4, 6, 90⟩,
  ⟨989, 72, 4, 6, 70⟩,
  ⟨989, 73, 4, 6, 90⟩,
  ⟨989, 80, 4, 6, 70⟩,
  ⟨989, 84, 4, 6, 90⟩,
  ⟨989, 128, 4, 4, 44⟩,
  ⟨989, 129, 4, 4, 70⟩,
  ⟨989, 132, 4, 4, 70⟩,
  ⟨989, 133, 4, 6, 90⟩,
  ⟨989, 136, 4, 6, 70⟩,
  ⟨989, 137, 4, 6, 90⟩,
  ⟨989, 144, 4, 6, 70⟩,
  ⟨989, 148, 4, 6, 90⟩,
  ⟨989, 192, 4, 6, 70⟩,
  ⟨989, 193, 4, 6, 90⟩,
  ⟨989, 196, 4, 6, 90⟩,
  ⟨989, 197, 4, 8, 104⟩,
  ⟨989, 200, 4, 8, 90⟩,
  ⟨989, 201, 3, 8, 102⟩,
  ⟨989, 208, 4, 8, 90⟩,
  ⟨989, 212, 3, 8, 102⟩,
  ⟨989, 256, 4, 4, 44⟩,
  ⟨989, 257, 4, 4, 70⟩,
  ⟨989, 260, 4, 4, 70⟩,
  ⟨989, 261, 4, 6, 90⟩,
  ⟨989, 264, 4, 6, 70⟩,
  ⟨989, 265, 4, 6, 90⟩,
  ⟨989, 272, 4, 6, 70⟩,
  ⟨989, 276, 4, 6, 90⟩,
  ⟨989, 320, 4, 6, 70⟩,
  ⟨989, 321, 4, 6, 90⟩,
  ⟨989, 324, 4, 6, 90⟩,
  ⟨989, 325, 4, 8, 104⟩,
  ⟨989, 328, 4, 8, 90⟩,
  ⟨989, 329, 3, 8, 102⟩,
  ⟨989, 336, 4, 8, 90⟩,
  ⟨989, 340, 3, 8, 102⟩,
  ⟨989, 384, 4, 6, 70⟩,
  ⟨989, 385, 4, 6, 90⟩,
  ⟨989, 388, 4, 6, 90⟩,
  ⟨989, 389, 4, 8, 104⟩,
  ⟨989, 392, 4, 8, 90⟩,
  ⟨989, 393, 3, 8, 102⟩,
  ⟨989, 400, 4, 8, 90⟩,
  ⟨989, 404, 3, 8, 102⟩,
  ⟨989, 448, 3, 8, 90⟩,
  ⟨989, 449, 3, 8, 100⟩,
  ⟨989, 452, 3, 8, 100⟩,
  ⟨989, 456, 3, 8, 94⟩,
  ⟨989, 464, 3, 8, 94⟩,
  ⟨989, 512, 4, 4, 44⟩,
  ⟨989, 513, 4, 4, 70⟩,
  ⟨989, 516, 4, 4, 70⟩,
  ⟨989, 517, 4, 6, 90⟩,
  ⟨989, 520, 4, 6, 70⟩,
  ⟨989, 521, 4, 6, 90⟩,
  ⟨989, 528, 4, 6, 70⟩,
  ⟨989, 532, 4, 6, 90⟩,
  ⟨989, 576, 4, 6, 70⟩,
  ⟨989, 577, 4, 6, 90⟩,
  ⟨989, 580, 4, 6, 90⟩,
  ⟨989, 581, 4, 8, 104⟩,
  ⟨989, 584, 4, 8, 90⟩,
  ⟨989, 585, 3, 8, 102⟩,
  ⟨989, 592, 4, 8, 90⟩,
  ⟨989, 596, 3, 8, 102⟩,
  ⟨989, 640, 4, 6, 70⟩,
  ⟨989, 641, 4, 6, 90⟩,
  ⟨989, 644, 4, 6, 90⟩,
  ⟨989, 645, 4, 8, 104⟩]

theorem erdos1011PriceS10A4L5Range989J0Keys : erdos1011PriceS10A4L5Range989J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range989J0Domain 989 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range989J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range989J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range989J0 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 648)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range989J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range989J0Keys erdos1011PriceS10A4L5Range989J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range989J0
