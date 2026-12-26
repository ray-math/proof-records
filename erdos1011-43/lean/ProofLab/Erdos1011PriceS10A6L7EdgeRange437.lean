import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange437Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 8, 4, 50⟩,
  ⟨437, 4, 8, 4, 50⟩,
  ⟨437, 5, 8, 6, 80⟩,
  ⟨437, 16, 8, 6, 52⟩,
  ⟨437, 17, 8, 6, 82⟩,
  ⟨437, 20, 8, 6, 84⟩,
  ⟨437, 21, 8, 6, 100⟩,
  ⟨437, 32, 8, 6, 52⟩,
  ⟨437, 33, 8, 6, 84⟩,
  ⟨437, 36, 8, 6, 82⟩,
  ⟨437, 37, 8, 6, 100⟩,
  ⟨437, 128, 8, 8, 52⟩,
  ⟨437, 129, 6, 8, 82⟩,
  ⟨437, 132, 6, 8, 82⟩,
  ⟨437, 133, 6, 8, 96⟩,
  ⟨437, 144, 6, 8, 82⟩,
  ⟨437, 145, 6, 8, 96⟩,
  ⟨437, 148, 6, 8, 98⟩,
  ⟨437, 149, 6, 8, 102⟩,
  ⟨437, 160, 6, 8, 82⟩,
  ⟨437, 161, 6, 8, 98⟩,
  ⟨437, 164, 6, 8, 96⟩,
  ⟨437, 165, 6, 8, 102⟩,
  ⟨437, 256, 8, 8, 52⟩,
  ⟨437, 257, 6, 8, 82⟩,
  ⟨437, 260, 6, 8, 82⟩,
  ⟨437, 261, 6, 8, 96⟩,
  ⟨437, 272, 6, 8, 82⟩,
  ⟨437, 273, 6, 8, 96⟩,
  ⟨437, 276, 6, 8, 98⟩,
  ⟨437, 277, 6, 8, 102⟩,
  ⟨437, 288, 6, 8, 82⟩,
  ⟨437, 289, 6, 8, 98⟩,
  ⟨437, 292, 6, 8, 96⟩,
  ⟨437, 293, 6, 8, 102⟩,
  ⟨437, 384, 6, 10, 74⟩,
  ⟨437, 385, 4, 10, 90⟩,
  ⟨437, 388, 4, 10, 90⟩,
  ⟨437, 389, 4, 10, 94⟩,
  ⟨437, 400, 4, 10, 84⟩,
  ⟨437, 401, 4, 10, 88⟩,
  ⟨437, 404, 4, 10, 90⟩,
  ⟨437, 405, 4, 10, 88⟩,
  ⟨437, 416, 4, 10, 84⟩,
  ⟨437, 417, 4, 10, 90⟩,
  ⟨437, 420, 4, 10, 88⟩,
  ⟨437, 421, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange437Keys : erdos1011PriceS10A6L7EdgeRange437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange437Domain 437 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange437Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange437Keys erdos1011PriceS10A6L7EdgeRange437Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange437
