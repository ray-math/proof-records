import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange997J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L5StarRange997J0Table : List Erdos1011PriceWitness := [
  ⟨997, 1, 6, 2, 40⟩,
  ⟨997, 4, 6, 2, 40⟩,
  ⟨997, 5, 4, 4, 68⟩,
  ⟨997, 32, 6, 6, 42⟩,
  ⟨997, 33, 4, 6, 68⟩,
  ⟨997, 36, 4, 6, 68⟩,
  ⟨997, 37, 4, 6, 82⟩,
  ⟨997, 64, 6, 6, 42⟩,
  ⟨997, 65, 4, 6, 68⟩,
  ⟨997, 68, 4, 6, 68⟩,
  ⟨997, 69, 4, 6, 82⟩,
  ⟨997, 96, 4, 6, 68⟩,
  ⟨997, 97, 4, 6, 84⟩,
  ⟨997, 100, 4, 6, 84⟩,
  ⟨997, 101, 4, 8, 92⟩,
  ⟨997, 128, 6, 6, 42⟩,
  ⟨997, 129, 4, 6, 68⟩,
  ⟨997, 132, 4, 6, 68⟩,
  ⟨997, 133, 4, 6, 82⟩,
  ⟨997, 160, 4, 6, 68⟩,
  ⟨997, 161, 4, 6, 84⟩,
  ⟨997, 164, 4, 6, 84⟩,
  ⟨997, 165, 4, 8, 92⟩,
  ⟨997, 192, 4, 6, 68⟩,
  ⟨997, 193, 4, 6, 84⟩,
  ⟨997, 196, 4, 6, 84⟩,
  ⟨997, 197, 4, 8, 92⟩,
  ⟨997, 224, 4, 8, 84⟩,
  ⟨997, 225, 4, 8, 94⟩,
  ⟨997, 228, 4, 8, 94⟩,
  ⟨997, 229, 4, 8, 98⟩,
  ⟨997, 256, 6, 6, 42⟩,
  ⟨997, 257, 4, 6, 68⟩,
  ⟨997, 260, 4, 6, 68⟩,
  ⟨997, 261, 4, 6, 82⟩,
  ⟨997, 288, 4, 6, 68⟩,
  ⟨997, 289, 4, 6, 84⟩,
  ⟨997, 292, 4, 6, 84⟩,
  ⟨997, 293, 4, 8, 92⟩,
  ⟨997, 320, 4, 6, 68⟩,
  ⟨997, 321, 4, 6, 84⟩,
  ⟨997, 324, 4, 6, 84⟩,
  ⟨997, 325, 4, 8, 92⟩,
  ⟨997, 352, 4, 8, 84⟩,
  ⟨997, 353, 4, 8, 94⟩,
  ⟨997, 356, 4, 8, 94⟩,
  ⟨997, 357, 4, 8, 98⟩,
  ⟨997, 384, 4, 6, 68⟩,
  ⟨997, 385, 4, 6, 84⟩,
  ⟨997, 388, 4, 6, 84⟩,
  ⟨997, 389, 4, 8, 92⟩,
  ⟨997, 416, 4, 8, 84⟩,
  ⟨997, 417, 4, 8, 94⟩,
  ⟨997, 420, 4, 8, 94⟩,
  ⟨997, 421, 4, 8, 98⟩,
  ⟨997, 448, 4, 8, 84⟩,
  ⟨997, 449, 4, 8, 94⟩,
  ⟨997, 452, 4, 8, 94⟩,
  ⟨997, 453, 4, 8, 98⟩,
  ⟨997, 480, 2, 10, 90⟩,
  ⟨997, 481, 2, 10, 94⟩,
  ⟨997, 484, 2, 10, 94⟩,
  ⟨997, 485, 2, 10, 96⟩,
  ⟨997, 512, 6, 6, 42⟩,
  ⟨997, 513, 4, 6, 68⟩,
  ⟨997, 516, 4, 6, 68⟩,
  ⟨997, 517, 4, 6, 82⟩,
  ⟨997, 544, 4, 6, 68⟩,
  ⟨997, 545, 4, 6, 84⟩,
  ⟨997, 548, 4, 6, 84⟩,
  ⟨997, 549, 4, 8, 92⟩,
  ⟨997, 576, 4, 6, 68⟩,
  ⟨997, 577, 4, 6, 84⟩,
  ⟨997, 580, 4, 6, 84⟩,
  ⟨997, 581, 4, 8, 92⟩,
  ⟨997, 608, 4, 8, 84⟩,
  ⟨997, 609, 4, 8, 94⟩,
  ⟨997, 612, 4, 8, 94⟩,
  ⟨997, 613, 4, 8, 98⟩,
  ⟨997, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L5StarRange997J0Keys : erdos1011PriceS10A6L5StarRange997J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange997J0Domain 997 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange997J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange997J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange997J0 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange997J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange997J0Keys erdos1011PriceS10A6L5StarRange997J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange997J0
