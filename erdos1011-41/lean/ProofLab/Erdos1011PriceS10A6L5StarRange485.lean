import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange485Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange485Table : List Erdos1011PriceWitness := [
  ⟨485, 1, 8, 4, 46⟩,
  ⟨485, 4, 8, 4, 46⟩,
  ⟨485, 5, 6, 6, 76⟩,
  ⟨485, 32, 8, 8, 48⟩,
  ⟨485, 33, 6, 8, 76⟩,
  ⟨485, 36, 6, 8, 76⟩,
  ⟨485, 37, 6, 8, 90⟩,
  ⟨485, 64, 8, 8, 48⟩,
  ⟨485, 65, 6, 8, 76⟩,
  ⟨485, 68, 6, 8, 76⟩,
  ⟨485, 69, 6, 8, 90⟩,
  ⟨485, 96, 6, 8, 76⟩,
  ⟨485, 97, 6, 8, 92⟩,
  ⟨485, 100, 6, 8, 92⟩,
  ⟨485, 101, 6, 10, 96⟩,
  ⟨485, 128, 8, 8, 48⟩,
  ⟨485, 129, 6, 8, 76⟩,
  ⟨485, 132, 6, 8, 76⟩,
  ⟨485, 133, 6, 8, 90⟩,
  ⟨485, 160, 6, 8, 76⟩,
  ⟨485, 161, 6, 8, 92⟩,
  ⟨485, 164, 6, 8, 92⟩,
  ⟨485, 165, 6, 10, 96⟩,
  ⟨485, 192, 6, 8, 76⟩,
  ⟨485, 193, 6, 8, 92⟩,
  ⟨485, 196, 6, 8, 92⟩,
  ⟨485, 197, 6, 10, 96⟩,
  ⟨485, 224, 4, 10, 92⟩,
  ⟨485, 225, 4, 10, 98⟩,
  ⟨485, 228, 4, 10, 98⟩,
  ⟨485, 229, 6, 10, 94⟩,
  ⟨485, 256, 8, 8, 48⟩,
  ⟨485, 257, 6, 8, 76⟩,
  ⟨485, 260, 6, 8, 76⟩,
  ⟨485, 261, 6, 8, 90⟩,
  ⟨485, 288, 6, 8, 76⟩,
  ⟨485, 289, 6, 8, 92⟩,
  ⟨485, 292, 6, 8, 92⟩,
  ⟨485, 293, 6, 10, 96⟩,
  ⟨485, 320, 6, 8, 76⟩,
  ⟨485, 321, 6, 8, 92⟩,
  ⟨485, 324, 6, 8, 92⟩,
  ⟨485, 325, 6, 10, 96⟩,
  ⟨485, 352, 4, 10, 92⟩,
  ⟨485, 353, 4, 10, 98⟩,
  ⟨485, 356, 4, 10, 98⟩,
  ⟨485, 357, 6, 10, 94⟩,
  ⟨485, 384, 6, 8, 76⟩,
  ⟨485, 385, 6, 8, 92⟩,
  ⟨485, 388, 6, 8, 92⟩,
  ⟨485, 389, 6, 10, 96⟩,
  ⟨485, 416, 4, 10, 92⟩,
  ⟨485, 417, 4, 10, 98⟩,
  ⟨485, 420, 4, 10, 98⟩,
  ⟨485, 421, 6, 10, 94⟩,
  ⟨485, 448, 4, 10, 92⟩,
  ⟨485, 449, 4, 10, 98⟩,
  ⟨485, 452, 4, 10, 98⟩,
  ⟨485, 453, 6, 10, 94⟩,
  ⟨485, 480, 2, 12, 82⟩,
  ⟨485, 481, 0, 12, 76⟩,
  ⟨485, 484, 0, 12, 76⟩,
  ⟨485, 485, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange485Keys : erdos1011PriceS10A6L5StarRange485Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange485Domain 485 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange485Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange485Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange485 {R J : Nat}
    (hR : 485 ≤ R ∧ R < 486) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange485Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange485Keys erdos1011PriceS10A6L5StarRange485Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange485
