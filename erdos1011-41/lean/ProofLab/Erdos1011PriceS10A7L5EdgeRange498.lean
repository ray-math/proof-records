import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange498Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange498Table : List Erdos1011PriceWitness := [
  ⟨498, 2, 8, 4, 46⟩,
  ⟨498, 16, 8, 4, 46⟩,
  ⟨498, 18, 6, 6, 76⟩,
  ⟨498, 32, 8, 8, 48⟩,
  ⟨498, 34, 6, 8, 76⟩,
  ⟨498, 48, 6, 8, 76⟩,
  ⟨498, 50, 6, 8, 90⟩,
  ⟨498, 64, 8, 8, 48⟩,
  ⟨498, 66, 6, 8, 76⟩,
  ⟨498, 80, 6, 8, 76⟩,
  ⟨498, 82, 6, 8, 90⟩,
  ⟨498, 96, 6, 8, 76⟩,
  ⟨498, 98, 6, 8, 92⟩,
  ⟨498, 112, 6, 8, 92⟩,
  ⟨498, 114, 6, 10, 96⟩,
  ⟨498, 128, 8, 8, 48⟩,
  ⟨498, 130, 6, 8, 76⟩,
  ⟨498, 144, 6, 8, 76⟩,
  ⟨498, 146, 6, 8, 90⟩,
  ⟨498, 160, 6, 8, 76⟩,
  ⟨498, 162, 6, 8, 92⟩,
  ⟨498, 176, 6, 8, 92⟩,
  ⟨498, 178, 6, 10, 96⟩,
  ⟨498, 192, 6, 8, 76⟩,
  ⟨498, 194, 6, 8, 92⟩,
  ⟨498, 208, 6, 8, 92⟩,
  ⟨498, 210, 6, 10, 96⟩,
  ⟨498, 224, 4, 10, 92⟩,
  ⟨498, 226, 4, 10, 98⟩,
  ⟨498, 240, 4, 10, 98⟩,
  ⟨498, 242, 6, 10, 94⟩,
  ⟨498, 256, 8, 8, 48⟩,
  ⟨498, 258, 6, 8, 76⟩,
  ⟨498, 272, 6, 8, 76⟩,
  ⟨498, 274, 6, 8, 90⟩,
  ⟨498, 288, 6, 8, 76⟩,
  ⟨498, 290, 6, 8, 92⟩,
  ⟨498, 304, 6, 8, 92⟩,
  ⟨498, 306, 6, 10, 96⟩,
  ⟨498, 320, 6, 8, 76⟩,
  ⟨498, 322, 6, 8, 92⟩,
  ⟨498, 336, 6, 8, 92⟩,
  ⟨498, 338, 6, 10, 96⟩,
  ⟨498, 352, 4, 10, 92⟩,
  ⟨498, 354, 4, 10, 98⟩,
  ⟨498, 368, 4, 10, 98⟩,
  ⟨498, 370, 6, 10, 94⟩,
  ⟨498, 384, 6, 8, 76⟩,
  ⟨498, 386, 6, 8, 92⟩,
  ⟨498, 400, 6, 8, 92⟩,
  ⟨498, 402, 6, 10, 96⟩,
  ⟨498, 416, 4, 10, 92⟩,
  ⟨498, 418, 4, 10, 98⟩,
  ⟨498, 432, 4, 10, 98⟩,
  ⟨498, 434, 6, 10, 94⟩,
  ⟨498, 448, 4, 10, 92⟩,
  ⟨498, 450, 4, 10, 98⟩,
  ⟨498, 464, 4, 10, 98⟩,
  ⟨498, 466, 6, 10, 94⟩,
  ⟨498, 480, 2, 12, 86⟩,
  ⟨498, 482, 2, 12, 84⟩,
  ⟨498, 496, 2, 12, 84⟩,
  ⟨498, 498, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange498Keys : erdos1011PriceS10A7L5EdgeRange498Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange498Domain 498 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange498Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange498Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange498 {R J : Nat}
    (hR : 498 ≤ R ∧ R < 499) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange498Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange498Keys erdos1011PriceS10A7L5EdgeRange498Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange498
