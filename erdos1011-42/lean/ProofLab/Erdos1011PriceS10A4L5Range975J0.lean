import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range975J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 645))
def erdos1011PriceS10A4L5Range975J0Table : List Erdos1011PriceWitness := [
  ⟨975, 1, 4, 2, 44⟩,
  ⟨975, 2, 4, 4, 44⟩,
  ⟨975, 4, 4, 4, 44⟩,
  ⟨975, 5, 4, 4, 70⟩,
  ⟨975, 8, 4, 2, 44⟩,
  ⟨975, 9, 4, 4, 70⟩,
  ⟨975, 10, 4, 4, 70⟩,
  ⟨975, 64, 4, 4, 44⟩,
  ⟨975, 65, 4, 4, 70⟩,
  ⟨975, 66, 4, 6, 70⟩,
  ⟨975, 68, 4, 6, 70⟩,
  ⟨975, 69, 4, 6, 90⟩,
  ⟨975, 72, 4, 4, 70⟩,
  ⟨975, 73, 4, 6, 90⟩,
  ⟨975, 74, 4, 6, 90⟩,
  ⟨975, 128, 4, 4, 44⟩,
  ⟨975, 129, 4, 4, 70⟩,
  ⟨975, 130, 4, 6, 70⟩,
  ⟨975, 132, 4, 6, 70⟩,
  ⟨975, 133, 4, 6, 90⟩,
  ⟨975, 136, 4, 4, 70⟩,
  ⟨975, 137, 4, 6, 90⟩,
  ⟨975, 138, 4, 6, 90⟩,
  ⟨975, 192, 4, 6, 70⟩,
  ⟨975, 193, 4, 6, 90⟩,
  ⟨975, 194, 4, 8, 90⟩,
  ⟨975, 196, 4, 8, 90⟩,
  ⟨975, 197, 3, 8, 102⟩,
  ⟨975, 200, 4, 6, 90⟩,
  ⟨975, 201, 4, 8, 104⟩,
  ⟨975, 202, 3, 8, 102⟩,
  ⟨975, 256, 4, 4, 44⟩,
  ⟨975, 257, 4, 4, 70⟩,
  ⟨975, 258, 4, 6, 70⟩,
  ⟨975, 260, 4, 6, 70⟩,
  ⟨975, 261, 4, 6, 90⟩,
  ⟨975, 264, 4, 4, 70⟩,
  ⟨975, 265, 4, 6, 90⟩,
  ⟨975, 266, 4, 6, 90⟩,
  ⟨975, 320, 4, 6, 70⟩,
  ⟨975, 321, 4, 6, 90⟩,
  ⟨975, 322, 4, 8, 90⟩,
  ⟨975, 324, 4, 8, 90⟩,
  ⟨975, 325, 3, 8, 102⟩,
  ⟨975, 328, 4, 6, 90⟩,
  ⟨975, 329, 4, 8, 104⟩,
  ⟨975, 330, 3, 8, 102⟩,
  ⟨975, 384, 4, 6, 70⟩,
  ⟨975, 385, 4, 6, 90⟩,
  ⟨975, 386, 4, 8, 90⟩,
  ⟨975, 388, 4, 8, 90⟩,
  ⟨975, 389, 3, 8, 102⟩,
  ⟨975, 392, 4, 6, 90⟩,
  ⟨975, 393, 4, 8, 104⟩,
  ⟨975, 394, 3, 8, 102⟩,
  ⟨975, 448, 3, 8, 90⟩,
  ⟨975, 449, 3, 8, 100⟩,
  ⟨975, 450, 3, 8, 94⟩,
  ⟨975, 452, 3, 8, 94⟩,
  ⟨975, 456, 3, 8, 100⟩,
  ⟨975, 512, 4, 4, 44⟩,
  ⟨975, 513, 4, 4, 70⟩,
  ⟨975, 514, 4, 6, 70⟩,
  ⟨975, 516, 4, 6, 70⟩,
  ⟨975, 517, 4, 6, 90⟩,
  ⟨975, 520, 4, 4, 70⟩,
  ⟨975, 521, 4, 6, 90⟩,
  ⟨975, 522, 4, 6, 90⟩,
  ⟨975, 576, 4, 6, 70⟩,
  ⟨975, 577, 4, 6, 90⟩,
  ⟨975, 578, 4, 8, 90⟩,
  ⟨975, 580, 4, 8, 90⟩,
  ⟨975, 581, 3, 8, 102⟩,
  ⟨975, 584, 4, 6, 90⟩,
  ⟨975, 585, 4, 8, 104⟩,
  ⟨975, 586, 3, 8, 102⟩,
  ⟨975, 640, 4, 6, 70⟩,
  ⟨975, 641, 4, 6, 90⟩,
  ⟨975, 642, 4, 8, 90⟩,
  ⟨975, 644, 4, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range975J0Keys : erdos1011PriceS10A4L5Range975J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range975J0Domain 975 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range975J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range975J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range975J0 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 645)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range975J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range975J0Keys erdos1011PriceS10A4L5Range975J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range975J0
