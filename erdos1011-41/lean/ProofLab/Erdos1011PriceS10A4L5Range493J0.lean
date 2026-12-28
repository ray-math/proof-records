import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range493J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS10A4L5Range493J0Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 6, 2, 48⟩,
  ⟨493, 4, 6, 4, 50⟩,
  ⟨493, 5, 6, 4, 80⟩,
  ⟨493, 8, 6, 4, 50⟩,
  ⟨493, 9, 6, 4, 80⟩,
  ⟨493, 32, 6, 6, 50⟩,
  ⟨493, 33, 6, 6, 80⟩,
  ⟨493, 36, 6, 6, 82⟩,
  ⟨493, 37, 6, 6, 102⟩,
  ⟨493, 40, 6, 6, 82⟩,
  ⟨493, 41, 6, 6, 102⟩,
  ⟨493, 64, 6, 6, 50⟩,
  ⟨493, 65, 6, 6, 80⟩,
  ⟨493, 68, 6, 6, 82⟩,
  ⟨493, 69, 6, 6, 102⟩,
  ⟨493, 72, 6, 6, 82⟩,
  ⟨493, 73, 6, 6, 102⟩,
  ⟨493, 96, 4, 8, 80⟩,
  ⟨493, 97, 4, 8, 96⟩,
  ⟨493, 100, 4, 8, 94⟩,
  ⟨493, 101, 4, 8, 102⟩,
  ⟨493, 104, 4, 8, 94⟩,
  ⟨493, 105, 4, 8, 102⟩,
  ⟨493, 128, 6, 6, 50⟩,
  ⟨493, 129, 6, 6, 80⟩,
  ⟨493, 132, 6, 6, 82⟩,
  ⟨493, 133, 6, 6, 102⟩,
  ⟨493, 136, 6, 6, 82⟩,
  ⟨493, 137, 6, 6, 102⟩,
  ⟨493, 160, 4, 8, 80⟩,
  ⟨493, 161, 4, 8, 96⟩,
  ⟨493, 164, 4, 8, 94⟩,
  ⟨493, 165, 4, 8, 102⟩,
  ⟨493, 168, 4, 8, 94⟩,
  ⟨493, 169, 4, 8, 102⟩,
  ⟨493, 192, 4, 8, 80⟩,
  ⟨493, 193, 4, 8, 96⟩,
  ⟨493, 196, 4, 8, 94⟩,
  ⟨493, 197, 4, 8, 102⟩,
  ⟨493, 200, 4, 8, 94⟩,
  ⟨493, 201, 4, 8, 102⟩,
  ⟨493, 224, 4, 8, 86⟩,
  ⟨493, 225, 4, 8, 94⟩,
  ⟨493, 228, 4, 8, 92⟩,
  ⟨493, 232, 4, 8, 92⟩,
  ⟨493, 256, 6, 6, 50⟩,
  ⟨493, 257, 6, 6, 80⟩,
  ⟨493, 260, 6, 6, 82⟩,
  ⟨493, 261, 6, 6, 102⟩,
  ⟨493, 264, 6, 6, 82⟩,
  ⟨493, 265, 6, 6, 102⟩,
  ⟨493, 288, 4, 8, 80⟩,
  ⟨493, 289, 4, 8, 96⟩,
  ⟨493, 292, 4, 8, 94⟩,
  ⟨493, 293, 4, 8, 102⟩,
  ⟨493, 296, 4, 8, 94⟩,
  ⟨493, 297, 4, 8, 102⟩,
  ⟨493, 320, 4, 8, 80⟩,
  ⟨493, 321, 4, 8, 96⟩,
  ⟨493, 324, 4, 8, 94⟩,
  ⟨493, 325, 4, 8, 102⟩,
  ⟨493, 328, 4, 8, 94⟩,
  ⟨493, 329, 4, 8, 102⟩,
  ⟨493, 352, 4, 8, 86⟩,
  ⟨493, 353, 4, 8, 94⟩,
  ⟨493, 356, 4, 8, 92⟩,
  ⟨493, 360, 4, 8, 92⟩,
  ⟨493, 384, 4, 8, 80⟩,
  ⟨493, 385, 4, 8, 96⟩,
  ⟨493, 388, 4, 8, 94⟩,
  ⟨493, 389, 4, 8, 102⟩,
  ⟨493, 392, 4, 8, 94⟩,
  ⟨493, 393, 4, 8, 102⟩,
  ⟨493, 416, 4, 8, 86⟩,
  ⟨493, 417, 4, 8, 94⟩,
  ⟨493, 420, 4, 8, 92⟩,
  ⟨493, 424, 4, 8, 92⟩,
  ⟨493, 448, 4, 8, 86⟩,
  ⟨493, 449, 4, 8, 94⟩,
  ⟨493, 452, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range493J0Keys : erdos1011PriceS10A4L5Range493J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range493J0Domain 493 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range493J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range493J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range493J0 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range493J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range493J0Keys erdos1011PriceS10A4L5Range493J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range493J0
