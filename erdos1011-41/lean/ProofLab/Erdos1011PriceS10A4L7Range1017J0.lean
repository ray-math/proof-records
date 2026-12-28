import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1017J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 785))
def erdos1011PriceS10A4L7Range1017J0Table : List Erdos1011PriceWitness := [
  ⟨1017, 1, 4, 2, 32⟩,
  ⟨1017, 8, 4, 2, 32⟩,
  ⟨1017, 9, 3, 4, 56⟩,
  ⟨1017, 16, 4, 4, 32⟩,
  ⟨1017, 17, 3, 5, 58⟩,
  ⟨1017, 32, 4, 4, 32⟩,
  ⟨1017, 33, 3, 5, 58⟩,
  ⟨1017, 40, 3, 5, 58⟩,
  ⟨1017, 41, 3, 5, 73⟩,
  ⟨1017, 64, 4, 4, 32⟩,
  ⟨1017, 72, 3, 5, 58⟩,
  ⟨1017, 80, 3, 5, 58⟩,
  ⟨1017, 128, 4, 4, 32⟩,
  ⟨1017, 129, 3, 5, 58⟩,
  ⟨1017, 136, 3, 5, 58⟩,
  ⟨1017, 137, 3, 5, 73⟩,
  ⟨1017, 144, 3, 5, 58⟩,
  ⟨1017, 145, 3, 6, 74⟩,
  ⟨1017, 160, 3, 5, 58⟩,
  ⟨1017, 161, 3, 6, 74⟩,
  ⟨1017, 168, 3, 6, 74⟩,
  ⟨1017, 169, 3, 6, 86⟩,
  ⟨1017, 192, 3, 5, 58⟩,
  ⟨1017, 200, 3, 6, 74⟩,
  ⟨1017, 208, 3, 6, 75⟩,
  ⟨1017, 256, 4, 4, 32⟩,
  ⟨1017, 257, 3, 5, 58⟩,
  ⟨1017, 264, 3, 5, 58⟩,
  ⟨1017, 265, 3, 5, 73⟩,
  ⟨1017, 272, 3, 5, 58⟩,
  ⟨1017, 273, 3, 6, 74⟩,
  ⟨1017, 288, 3, 5, 58⟩,
  ⟨1017, 289, 3, 6, 74⟩,
  ⟨1017, 296, 3, 6, 74⟩,
  ⟨1017, 297, 3, 6, 86⟩,
  ⟨1017, 320, 3, 5, 58⟩,
  ⟨1017, 328, 3, 6, 74⟩,
  ⟨1017, 336, 3, 6, 75⟩,
  ⟨1017, 384, 3, 5, 58⟩,
  ⟨1017, 385, 3, 6, 74⟩,
  ⟨1017, 392, 3, 6, 74⟩,
  ⟨1017, 393, 3, 6, 86⟩,
  ⟨1017, 400, 3, 6, 75⟩,
  ⟨1017, 401, 3, 8, 87⟩,
  ⟨1017, 416, 3, 6, 75⟩,
  ⟨1017, 417, 3, 8, 87⟩,
  ⟨1017, 424, 3, 8, 87⟩,
  ⟨1017, 448, 3, 6, 75⟩,
  ⟨1017, 456, 3, 8, 87⟩,
  ⟨1017, 464, 3, 8, 86⟩,
  ⟨1017, 512, 4, 4, 32⟩,
  ⟨1017, 513, 3, 5, 58⟩,
  ⟨1017, 520, 3, 5, 58⟩,
  ⟨1017, 521, 3, 5, 73⟩,
  ⟨1017, 528, 3, 5, 58⟩,
  ⟨1017, 529, 3, 6, 74⟩,
  ⟨1017, 544, 3, 5, 58⟩,
  ⟨1017, 545, 3, 6, 74⟩,
  ⟨1017, 552, 3, 6, 74⟩,
  ⟨1017, 553, 3, 6, 86⟩,
  ⟨1017, 576, 3, 5, 58⟩,
  ⟨1017, 584, 3, 6, 74⟩,
  ⟨1017, 592, 3, 6, 75⟩,
  ⟨1017, 640, 3, 5, 58⟩,
  ⟨1017, 641, 3, 6, 74⟩,
  ⟨1017, 648, 3, 6, 74⟩,
  ⟨1017, 649, 3, 6, 86⟩,
  ⟨1017, 656, 3, 6, 75⟩,
  ⟨1017, 657, 3, 8, 87⟩,
  ⟨1017, 672, 3, 6, 75⟩,
  ⟨1017, 673, 3, 8, 87⟩,
  ⟨1017, 680, 3, 8, 87⟩,
  ⟨1017, 704, 3, 6, 75⟩,
  ⟨1017, 712, 3, 8, 87⟩,
  ⟨1017, 720, 3, 8, 86⟩,
  ⟨1017, 768, 3, 5, 58⟩,
  ⟨1017, 769, 3, 6, 74⟩,
  ⟨1017, 776, 3, 6, 74⟩,
  ⟨1017, 777, 3, 6, 86⟩,
  ⟨1017, 784, 3, 6, 75⟩]

theorem erdos1011PriceS10A4L7Range1017J0Keys : erdos1011PriceS10A4L7Range1017J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1017J0Domain 1017 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1017J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1017J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1017J0 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 785)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1017J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1017J0Keys erdos1011PriceS10A4L7Range1017J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1017J0
