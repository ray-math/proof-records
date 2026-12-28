import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange221Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange221Table : List Erdos1011PriceWitness := [
  ⟨221, 1, 8, 6, 52⟩,
  ⟨221, 4, 8, 6, 52⟩,
  ⟨221, 5, 8, 8, 86⟩,
  ⟨221, 8, 8, 8, 52⟩,
  ⟨221, 9, 6, 8, 86⟩,
  ⟨221, 16, 8, 6, 52⟩,
  ⟨221, 17, 8, 8, 84⟩,
  ⟨221, 20, 8, 8, 84⟩,
  ⟨221, 21, 8, 8, 104⟩,
  ⟨221, 64, 8, 6, 52⟩,
  ⟨221, 68, 8, 8, 84⟩,
  ⟨221, 72, 6, 8, 86⟩,
  ⟨221, 80, 8, 8, 86⟩,
  ⟨221, 84, 8, 8, 104⟩,
  ⟨221, 128, 8, 8, 52⟩,
  ⟨221, 129, 6, 8, 86⟩,
  ⟨221, 132, 6, 8, 86⟩,
  ⟨221, 133, 6, 10, 102⟩,
  ⟨221, 136, 6, 10, 78⟩,
  ⟨221, 137, 6, 10, 94⟩,
  ⟨221, 144, 6, 8, 86⟩,
  ⟨221, 145, 6, 10, 100⟩,
  ⟨221, 148, 6, 10, 100⟩,
  ⟨221, 149, 6, 10, 106⟩,
  ⟨221, 192, 6, 8, 86⟩,
  ⟨221, 196, 6, 10, 100⟩,
  ⟨221, 200, 6, 10, 94⟩,
  ⟨221, 208, 6, 10, 102⟩,
  ⟨221, 212, 6, 10, 106⟩,
  ⟨222, 2, 8, 6, 54⟩,
  ⟨222, 4, 8, 8, 54⟩,
  ⟨222, 8, 8, 8, 54⟩,
  ⟨222, 10, 8, 8, 88⟩,
  ⟨222, 16, 8, 6, 54⟩,
  ⟨222, 18, 8, 8, 86⟩,
  ⟨222, 20, 8, 8, 88⟩,
  ⟨222, 64, 8, 4, 52⟩,
  ⟨222, 66, 8, 6, 86⟩,
  ⟨222, 68, 8, 8, 86⟩,
  ⟨222, 72, 8, 8, 86⟩,
  ⟨222, 74, 8, 8, 106⟩,
  ⟨222, 80, 8, 6, 86⟩,
  ⟨222, 82, 8, 8, 104⟩,
  ⟨222, 84, 8, 8, 106⟩,
  ⟨222, 128, 8, 8, 54⟩,
  ⟨222, 130, 8, 8, 88⟩,
  ⟨222, 132, 6, 10, 86⟩,
  ⟨222, 136, 6, 10, 86⟩,
  ⟨222, 138, 6, 10, 102⟩,
  ⟨222, 144, 8, 8, 88⟩,
  ⟨222, 146, 8, 10, 106⟩,
  ⟨222, 148, 6, 10, 102⟩,
  ⟨222, 192, 8, 8, 86⟩,
  ⟨222, 194, 8, 8, 106⟩,
  ⟨222, 196, 6, 10, 102⟩,
  ⟨222, 200, 6, 10, 102⟩,
  ⟨222, 202, 6, 10, 108⟩,
  ⟨222, 208, 8, 8, 106⟩,
  ⟨222, 210, 8, 10, 110⟩,
  ⟨222, 212, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange221Keys : erdos1011PriceS10A6L7EdgeRange221Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange221Domain 221 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange221Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange221Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange221 {R J : Nat}
    (hR : 221 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange221Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange221Keys erdos1011PriceS10A6L7EdgeRange221Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange221
