import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange165Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange165Table : List Erdos1011PriceWitness := [
  ⟨165, 1, 10, 8, 42⟩,
  ⟨165, 4, 10, 8, 44⟩,
  ⟨165, 5, 10, 8, 64⟩,
  ⟨165, 32, 10, 8, 44⟩,
  ⟨165, 33, 10, 8, 64⟩,
  ⟨165, 36, 10, 8, 64⟩,
  ⟨165, 37, 10, 10, 64⟩,
  ⟨165, 128, 8, 12, 40⟩,
  ⟨165, 129, 8, 10, 60⟩,
  ⟨165, 132, 8, 12, 58⟩,
  ⟨165, 133, 8, 12, 62⟩,
  ⟨165, 160, 8, 12, 58⟩,
  ⟨165, 161, 8, 12, 62⟩,
  ⟨165, 164, 6, 12, 58⟩,
  ⟨165, 165, 0, 12, 48⟩,
  ⟨166, 2, 10, 10, 40⟩,
  ⟨166, 4, 10, 10, 40⟩,
  ⟨166, 32, 10, 8, 40⟩,
  ⟨166, 34, 10, 10, 60⟩,
  ⟨166, 36, 10, 10, 60⟩,
  ⟨166, 128, 10, 10, 40⟩,
  ⟨166, 130, 8, 10, 62⟩,
  ⟨166, 132, 8, 10, 62⟩,
  ⟨166, 160, 8, 10, 62⟩,
  ⟨166, 162, 8, 12, 64⟩,
  ⟨166, 164, 8, 12, 64⟩,
  ⟨167, 1, 10, 8, 48⟩,
  ⟨167, 2, 8, 10, 48⟩,
  ⟨167, 4, 8, 8, 50⟩,
  ⟨167, 5, 8, 8, 76⟩,
  ⟨167, 32, 10, 6, 48⟩,
  ⟨167, 33, 8, 8, 76⟩,
  ⟨167, 34, 8, 10, 74⟩,
  ⟨167, 36, 8, 8, 74⟩,
  ⟨167, 37, 8, 10, 86⟩,
  ⟨167, 128, 8, 10, 48⟩,
  ⟨167, 129, 8, 10, 74⟩,
  ⟨167, 130, 8, 10, 74⟩,
  ⟨167, 132, 8, 10, 74⟩,
  ⟨167, 133, 8, 10, 86⟩,
  ⟨167, 160, 8, 10, 74⟩,
  ⟨167, 161, 8, 10, 86⟩,
  ⟨167, 162, 8, 10, 86⟩,
  ⟨167, 164, 8, 10, 84⟩,
  ⟨167, 165, 8, 10, 84⟩,
  ⟨168, 8, 10, 8, 36⟩,
  ⟨168, 32, 10, 8, 36⟩,
  ⟨168, 40, 10, 10, 46⟩,
  ⟨168, 128, 8, 12, 32⟩,
  ⟨168, 136, 8, 12, 42⟩,
  ⟨168, 160, 8, 12, 42⟩,
  ⟨168, 168, 0, 12, 36⟩,
  ⟨169, 1, 10, 8, 44⟩,
  ⟨169, 8, 10, 8, 44⟩,
  ⟨169, 9, 10, 8, 64⟩,
  ⟨169, 32, 10, 8, 42⟩,
  ⟨169, 33, 10, 8, 64⟩,
  ⟨169, 40, 10, 8, 64⟩,
  ⟨169, 41, 10, 10, 64⟩,
  ⟨169, 128, 8, 12, 40⟩,
  ⟨169, 129, 8, 12, 58⟩,
  ⟨169, 136, 8, 12, 58⟩,
  ⟨169, 137, 6, 12, 58⟩,
  ⟨169, 160, 8, 10, 60⟩,
  ⟨169, 161, 8, 12, 62⟩,
  ⟨169, 168, 8, 12, 62⟩,
  ⟨169, 169, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange165Keys : erdos1011PriceS10A6L7EdgeRange165Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange165Domain 165 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange165Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange165Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange165 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 170) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange165Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange165Keys erdos1011PriceS10A6L7EdgeRange165Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange165
