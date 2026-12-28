import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1011J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 562))
def erdos1011PriceS10A4L5Range1011J0Table : List Erdos1011PriceWitness := [
  ⟨1011, 1, 4, 4, 32⟩,
  ⟨1011, 2, 4, 2, 32⟩,
  ⟨1011, 16, 4, 2, 32⟩,
  ⟨1011, 18, 3, 4, 56⟩,
  ⟨1011, 32, 4, 4, 32⟩,
  ⟨1011, 33, 3, 5, 58⟩,
  ⟨1011, 34, 3, 5, 58⟩,
  ⟨1011, 48, 3, 5, 58⟩,
  ⟨1011, 50, 3, 5, 73⟩,
  ⟨1011, 64, 4, 4, 32⟩,
  ⟨1011, 65, 3, 5, 58⟩,
  ⟨1011, 66, 3, 5, 58⟩,
  ⟨1011, 80, 3, 5, 58⟩,
  ⟨1011, 82, 3, 5, 73⟩,
  ⟨1011, 96, 3, 5, 58⟩,
  ⟨1011, 97, 3, 6, 75⟩,
  ⟨1011, 98, 3, 6, 74⟩,
  ⟨1011, 112, 3, 6, 74⟩,
  ⟨1011, 114, 3, 6, 86⟩,
  ⟨1011, 128, 4, 4, 32⟩,
  ⟨1011, 129, 3, 5, 58⟩,
  ⟨1011, 130, 3, 5, 58⟩,
  ⟨1011, 144, 3, 5, 58⟩,
  ⟨1011, 146, 3, 5, 73⟩,
  ⟨1011, 160, 3, 5, 58⟩,
  ⟨1011, 161, 3, 6, 75⟩,
  ⟨1011, 162, 3, 6, 74⟩,
  ⟨1011, 176, 3, 6, 74⟩,
  ⟨1011, 178, 3, 6, 86⟩,
  ⟨1011, 192, 3, 5, 58⟩,
  ⟨1011, 193, 3, 6, 75⟩,
  ⟨1011, 194, 3, 6, 74⟩,
  ⟨1011, 208, 3, 6, 74⟩,
  ⟨1011, 210, 3, 6, 86⟩,
  ⟨1011, 224, 3, 6, 75⟩,
  ⟨1011, 225, 3, 8, 86⟩,
  ⟨1011, 226, 3, 8, 87⟩,
  ⟨1011, 240, 3, 8, 87⟩,
  ⟨1011, 256, 4, 4, 32⟩,
  ⟨1011, 257, 3, 5, 58⟩,
  ⟨1011, 258, 3, 5, 58⟩,
  ⟨1011, 272, 3, 5, 58⟩,
  ⟨1011, 274, 3, 5, 73⟩,
  ⟨1011, 288, 3, 5, 58⟩,
  ⟨1011, 289, 3, 6, 75⟩,
  ⟨1011, 290, 3, 6, 74⟩,
  ⟨1011, 304, 3, 6, 74⟩,
  ⟨1011, 306, 3, 6, 86⟩,
  ⟨1011, 320, 3, 5, 58⟩,
  ⟨1011, 321, 3, 6, 75⟩,
  ⟨1011, 322, 3, 6, 74⟩,
  ⟨1011, 336, 3, 6, 74⟩,
  ⟨1011, 338, 3, 6, 86⟩,
  ⟨1011, 352, 3, 6, 75⟩,
  ⟨1011, 353, 3, 8, 86⟩,
  ⟨1011, 354, 3, 8, 87⟩,
  ⟨1011, 368, 3, 8, 87⟩,
  ⟨1011, 384, 3, 5, 58⟩,
  ⟨1011, 385, 3, 6, 75⟩,
  ⟨1011, 386, 3, 6, 74⟩,
  ⟨1011, 400, 3, 6, 74⟩,
  ⟨1011, 402, 3, 6, 86⟩,
  ⟨1011, 416, 3, 6, 75⟩,
  ⟨1011, 417, 3, 8, 86⟩,
  ⟨1011, 418, 3, 8, 87⟩,
  ⟨1011, 432, 3, 8, 87⟩,
  ⟨1011, 448, 3, 6, 75⟩,
  ⟨1011, 449, 3, 8, 86⟩,
  ⟨1011, 450, 3, 8, 87⟩,
  ⟨1011, 464, 3, 8, 87⟩,
  ⟨1011, 480, 2, 8, 84⟩,
  ⟨1011, 512, 4, 4, 32⟩,
  ⟨1011, 513, 3, 5, 58⟩,
  ⟨1011, 514, 3, 5, 58⟩,
  ⟨1011, 528, 3, 5, 58⟩,
  ⟨1011, 530, 3, 5, 73⟩,
  ⟨1011, 544, 3, 5, 58⟩,
  ⟨1011, 545, 3, 6, 75⟩,
  ⟨1011, 546, 3, 6, 74⟩,
  ⟨1011, 560, 3, 6, 74⟩]

theorem erdos1011PriceS10A4L5Range1011J0Keys : erdos1011PriceS10A4L5Range1011J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1011J0Domain 1011 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1011J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1011J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1011J0 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 562)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1011J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1011J0Keys erdos1011PriceS10A4L5Range1011J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1011J0
