import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange170Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange170Table : List Erdos1011PriceWitness := [
  ⟨170, 2, 10, 8, 44⟩,
  ⟨170, 8, 10, 8, 42⟩,
  ⟨170, 10, 10, 8, 64⟩,
  ⟨170, 32, 10, 8, 44⟩,
  ⟨170, 34, 10, 8, 64⟩,
  ⟨170, 40, 10, 8, 64⟩,
  ⟨170, 42, 10, 10, 64⟩,
  ⟨170, 128, 8, 12, 40⟩,
  ⟨170, 130, 8, 12, 58⟩,
  ⟨170, 136, 8, 10, 60⟩,
  ⟨170, 138, 8, 12, 62⟩,
  ⟨170, 160, 8, 12, 58⟩,
  ⟨170, 162, 6, 12, 58⟩,
  ⟨170, 168, 8, 12, 62⟩,
  ⟨170, 170, 0, 12, 48⟩,
  ⟨171, 1, 10, 8, 52⟩,
  ⟨171, 2, 10, 8, 52⟩,
  ⟨171, 8, 10, 6, 50⟩,
  ⟨171, 9, 10, 8, 80⟩,
  ⟨171, 10, 10, 8, 82⟩,
  ⟨171, 32, 10, 6, 50⟩,
  ⟨171, 33, 10, 8, 82⟩,
  ⟨171, 34, 10, 8, 80⟩,
  ⟨171, 40, 10, 8, 78⟩,
  ⟨171, 41, 10, 8, 92⟩,
  ⟨171, 42, 10, 8, 92⟩,
  ⟨171, 128, 8, 10, 48⟩,
  ⟨171, 129, 8, 10, 74⟩,
  ⟨171, 130, 8, 10, 74⟩,
  ⟨171, 136, 8, 10, 74⟩,
  ⟨171, 137, 6, 10, 84⟩,
  ⟨171, 138, 6, 10, 86⟩,
  ⟨171, 160, 8, 10, 74⟩,
  ⟨171, 161, 6, 10, 86⟩,
  ⟨171, 162, 6, 10, 84⟩,
  ⟨171, 168, 8, 10, 84⟩,
  ⟨171, 169, 8, 10, 82⟩,
  ⟨171, 170, 8, 10, 82⟩,
  ⟨172, 4, 10, 10, 42⟩,
  ⟨172, 8, 10, 8, 42⟩,
  ⟨172, 32, 10, 8, 40⟩,
  ⟨172, 36, 10, 10, 62⟩,
  ⟨172, 40, 10, 10, 62⟩,
  ⟨172, 128, 8, 10, 42⟩,
  ⟨172, 132, 8, 12, 58⟩,
  ⟨172, 136, 8, 10, 60⟩,
  ⟨172, 160, 8, 10, 60⟩,
  ⟨172, 164, 8, 12, 62⟩,
  ⟨172, 168, 8, 12, 64⟩,
  ⟨173, 1, 10, 6, 50⟩,
  ⟨173, 4, 10, 8, 52⟩,
  ⟨173, 5, 10, 8, 82⟩,
  ⟨173, 8, 10, 8, 52⟩,
  ⟨173, 9, 10, 8, 80⟩,
  ⟨173, 32, 10, 6, 50⟩,
  ⟨173, 33, 10, 8, 78⟩,
  ⟨173, 36, 10, 8, 80⟩,
  ⟨173, 37, 10, 8, 92⟩,
  ⟨173, 40, 10, 8, 82⟩,
  ⟨173, 41, 10, 8, 92⟩,
  ⟨173, 128, 8, 10, 48⟩,
  ⟨173, 129, 8, 10, 74⟩,
  ⟨173, 132, 8, 10, 74⟩,
  ⟨173, 133, 6, 10, 86⟩,
  ⟨173, 136, 8, 10, 74⟩,
  ⟨173, 137, 6, 10, 84⟩,
  ⟨173, 160, 8, 10, 74⟩,
  ⟨173, 161, 8, 10, 84⟩,
  ⟨173, 164, 6, 10, 84⟩,
  ⟨173, 165, 8, 10, 82⟩,
  ⟨173, 168, 6, 10, 86⟩,
  ⟨173, 169, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange170Keys : erdos1011PriceS10A6L7EdgeRange170Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange170Domain 170 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange170Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange170Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange170 {R J : Nat}
    (hR : 170 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange170Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange170Keys erdos1011PriceS10A6L7EdgeRange170Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange170
