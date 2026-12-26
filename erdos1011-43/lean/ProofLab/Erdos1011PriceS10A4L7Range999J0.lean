import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range999J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 800))
def erdos1011PriceS10A4L7Range999J0Table : List Erdos1011PriceWitness := [
  ⟨999, 1, 4, 4, 32⟩,
  ⟨999, 2, 4, 4, 32⟩,
  ⟨999, 4, 4, 2, 32⟩,
  ⟨999, 5, 3, 5, 58⟩,
  ⟨999, 32, 4, 2, 32⟩,
  ⟨999, 33, 3, 5, 58⟩,
  ⟨999, 34, 3, 5, 58⟩,
  ⟨999, 36, 3, 4, 56⟩,
  ⟨999, 37, 3, 5, 73⟩,
  ⟨999, 64, 4, 4, 32⟩,
  ⟨999, 66, 3, 5, 58⟩,
  ⟨999, 68, 3, 5, 58⟩,
  ⟨999, 128, 4, 4, 32⟩,
  ⟨999, 129, 3, 5, 58⟩,
  ⟨999, 130, 3, 5, 58⟩,
  ⟨999, 132, 3, 5, 58⟩,
  ⟨999, 133, 3, 6, 74⟩,
  ⟨999, 160, 3, 5, 58⟩,
  ⟨999, 161, 3, 6, 74⟩,
  ⟨999, 162, 3, 6, 74⟩,
  ⟨999, 164, 3, 5, 73⟩,
  ⟨999, 165, 3, 6, 86⟩,
  ⟨999, 192, 3, 5, 58⟩,
  ⟨999, 194, 3, 6, 75⟩,
  ⟨999, 196, 3, 6, 74⟩,
  ⟨999, 256, 4, 4, 32⟩,
  ⟨999, 257, 3, 5, 58⟩,
  ⟨999, 258, 3, 5, 58⟩,
  ⟨999, 260, 3, 5, 58⟩,
  ⟨999, 261, 3, 6, 74⟩,
  ⟨999, 288, 3, 5, 58⟩,
  ⟨999, 289, 3, 6, 74⟩,
  ⟨999, 290, 3, 6, 74⟩,
  ⟨999, 292, 3, 5, 73⟩,
  ⟨999, 293, 3, 6, 86⟩,
  ⟨999, 320, 3, 5, 58⟩,
  ⟨999, 322, 3, 6, 75⟩,
  ⟨999, 324, 3, 6, 74⟩,
  ⟨999, 384, 3, 5, 58⟩,
  ⟨999, 385, 3, 6, 75⟩,
  ⟨999, 386, 3, 6, 75⟩,
  ⟨999, 388, 3, 6, 74⟩,
  ⟨999, 389, 3, 8, 87⟩,
  ⟨999, 416, 3, 6, 74⟩,
  ⟨999, 417, 3, 8, 87⟩,
  ⟨999, 418, 3, 8, 87⟩,
  ⟨999, 420, 3, 6, 86⟩,
  ⟨999, 448, 3, 6, 75⟩,
  ⟨999, 450, 3, 8, 86⟩,
  ⟨999, 452, 3, 8, 87⟩,
  ⟨999, 512, 4, 4, 32⟩,
  ⟨999, 513, 3, 5, 58⟩,
  ⟨999, 514, 3, 5, 58⟩,
  ⟨999, 516, 3, 5, 58⟩,
  ⟨999, 517, 3, 6, 74⟩,
  ⟨999, 544, 3, 5, 58⟩,
  ⟨999, 545, 3, 6, 74⟩,
  ⟨999, 546, 3, 6, 74⟩,
  ⟨999, 548, 3, 5, 73⟩,
  ⟨999, 549, 3, 6, 86⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 578, 3, 6, 75⟩,
  ⟨999, 580, 3, 6, 74⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 6, 75⟩,
  ⟨999, 642, 3, 6, 75⟩,
  ⟨999, 644, 3, 6, 74⟩,
  ⟨999, 645, 3, 8, 87⟩,
  ⟨999, 672, 3, 6, 74⟩,
  ⟨999, 673, 3, 8, 87⟩,
  ⟨999, 674, 3, 8, 87⟩,
  ⟨999, 676, 3, 6, 86⟩,
  ⟨999, 704, 3, 6, 75⟩,
  ⟨999, 706, 3, 8, 86⟩,
  ⟨999, 708, 3, 8, 87⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 769, 3, 6, 75⟩,
  ⟨999, 770, 3, 6, 75⟩,
  ⟨999, 772, 3, 6, 74⟩,
  ⟨999, 773, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L7Range999J0Keys : erdos1011PriceS10A4L7Range999J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range999J0Domain 999 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range999J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range999J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range999J0 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 800)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range999J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range999J0Keys erdos1011PriceS10A4L7Range999J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range999J0
