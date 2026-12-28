import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range501J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A4L5Range501J0Table : List Erdos1011PriceWitness := [
  ⟨501, 1, 6, 4, 50⟩,
  ⟨501, 4, 6, 2, 48⟩,
  ⟨501, 5, 6, 4, 80⟩,
  ⟨501, 16, 6, 4, 50⟩,
  ⟨501, 20, 6, 4, 80⟩,
  ⟨501, 32, 6, 6, 50⟩,
  ⟨501, 33, 6, 6, 82⟩,
  ⟨501, 36, 6, 6, 80⟩,
  ⟨501, 37, 6, 6, 102⟩,
  ⟨501, 48, 6, 6, 82⟩,
  ⟨501, 52, 6, 6, 102⟩,
  ⟨501, 64, 6, 6, 50⟩,
  ⟨501, 65, 6, 6, 82⟩,
  ⟨501, 68, 6, 6, 80⟩,
  ⟨501, 69, 6, 6, 102⟩,
  ⟨501, 80, 6, 6, 82⟩,
  ⟨501, 84, 6, 6, 102⟩,
  ⟨501, 96, 4, 8, 80⟩,
  ⟨501, 97, 4, 8, 94⟩,
  ⟨501, 100, 4, 8, 96⟩,
  ⟨501, 101, 4, 8, 102⟩,
  ⟨501, 112, 4, 8, 94⟩,
  ⟨501, 116, 4, 8, 102⟩,
  ⟨501, 128, 6, 6, 50⟩,
  ⟨501, 129, 6, 6, 82⟩,
  ⟨501, 132, 6, 6, 80⟩,
  ⟨501, 133, 6, 6, 102⟩,
  ⟨501, 144, 6, 6, 82⟩,
  ⟨501, 148, 6, 6, 102⟩,
  ⟨501, 160, 4, 8, 80⟩,
  ⟨501, 161, 4, 8, 94⟩,
  ⟨501, 164, 4, 8, 96⟩,
  ⟨501, 165, 4, 8, 102⟩,
  ⟨501, 176, 4, 8, 94⟩,
  ⟨501, 180, 4, 8, 102⟩,
  ⟨501, 192, 4, 8, 80⟩,
  ⟨501, 193, 4, 8, 94⟩,
  ⟨501, 196, 4, 8, 96⟩,
  ⟨501, 197, 4, 8, 102⟩,
  ⟨501, 208, 4, 8, 94⟩,
  ⟨501, 212, 4, 8, 102⟩,
  ⟨501, 224, 4, 8, 86⟩,
  ⟨501, 225, 4, 8, 92⟩,
  ⟨501, 228, 4, 8, 94⟩,
  ⟨501, 240, 4, 8, 92⟩,
  ⟨501, 256, 6, 6, 50⟩,
  ⟨501, 257, 6, 6, 82⟩,
  ⟨501, 260, 6, 6, 80⟩,
  ⟨501, 261, 6, 6, 102⟩,
  ⟨501, 272, 6, 6, 82⟩,
  ⟨501, 276, 6, 6, 102⟩,
  ⟨501, 288, 4, 8, 80⟩,
  ⟨501, 289, 4, 8, 94⟩,
  ⟨501, 292, 4, 8, 96⟩,
  ⟨501, 293, 4, 8, 102⟩,
  ⟨501, 304, 4, 8, 94⟩,
  ⟨501, 308, 4, 8, 102⟩,
  ⟨501, 320, 4, 8, 80⟩,
  ⟨501, 321, 4, 8, 94⟩,
  ⟨501, 324, 4, 8, 96⟩,
  ⟨501, 325, 4, 8, 102⟩,
  ⟨501, 336, 4, 8, 94⟩,
  ⟨501, 340, 4, 8, 102⟩,
  ⟨501, 352, 4, 8, 86⟩,
  ⟨501, 353, 4, 8, 92⟩,
  ⟨501, 356, 4, 8, 94⟩,
  ⟨501, 368, 4, 8, 92⟩,
  ⟨501, 384, 4, 8, 80⟩,
  ⟨501, 385, 4, 8, 94⟩,
  ⟨501, 388, 4, 8, 96⟩,
  ⟨501, 389, 4, 8, 102⟩,
  ⟨501, 400, 4, 8, 94⟩,
  ⟨501, 404, 4, 8, 102⟩,
  ⟨501, 416, 4, 8, 86⟩,
  ⟨501, 417, 4, 8, 92⟩,
  ⟨501, 420, 4, 8, 94⟩,
  ⟨501, 432, 4, 8, 92⟩,
  ⟨501, 448, 4, 8, 86⟩,
  ⟨501, 449, 4, 8, 92⟩,
  ⟨501, 452, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range501J0Keys : erdos1011PriceS10A4L5Range501J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range501J0Domain 501 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range501J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range501J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range501J0 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range501J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range501J0Keys erdos1011PriceS10A4L5Range501J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range501J0
