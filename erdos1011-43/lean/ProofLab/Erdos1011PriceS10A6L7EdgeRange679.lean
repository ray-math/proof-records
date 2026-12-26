import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange679Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange679Table : List Erdos1011PriceWitness := [
  ⟨679, 1, 8, 6, 46⟩,
  ⟨679, 2, 6, 8, 48⟩,
  ⟨679, 4, 8, 6, 48⟩,
  ⟨679, 5, 6, 6, 76⟩,
  ⟨679, 32, 8, 4, 46⟩,
  ⟨679, 33, 6, 6, 76⟩,
  ⟨679, 34, 6, 8, 74⟩,
  ⟨679, 36, 6, 6, 74⟩,
  ⟨679, 37, 6, 8, 90⟩,
  ⟨679, 128, 6, 8, 48⟩,
  ⟨679, 129, 6, 8, 74⟩,
  ⟨679, 130, 6, 8, 74⟩,
  ⟨679, 132, 6, 8, 74⟩,
  ⟨679, 133, 6, 8, 90⟩,
  ⟨679, 160, 6, 8, 74⟩,
  ⟨679, 161, 6, 8, 90⟩,
  ⟨679, 162, 6, 8, 90⟩,
  ⟨679, 164, 6, 8, 88⟩,
  ⟨679, 165, 6, 8, 96⟩,
  ⟨679, 512, 6, 8, 48⟩,
  ⟨679, 513, 6, 8, 74⟩,
  ⟨679, 514, 6, 8, 74⟩,
  ⟨679, 516, 6, 8, 74⟩,
  ⟨679, 517, 6, 8, 90⟩,
  ⟨679, 544, 6, 8, 74⟩,
  ⟨679, 545, 6, 8, 90⟩,
  ⟨679, 546, 6, 8, 90⟩,
  ⟨679, 548, 6, 8, 88⟩,
  ⟨679, 549, 6, 8, 96⟩,
  ⟨679, 640, 6, 8, 74⟩,
  ⟨679, 641, 6, 10, 90⟩,
  ⟨679, 642, 4, 10, 86⟩,
  ⟨679, 644, 6, 10, 90⟩,
  ⟨679, 645, 4, 10, 96⟩,
  ⟨679, 672, 6, 8, 90⟩,
  ⟨679, 673, 6, 10, 96⟩,
  ⟨679, 674, 4, 10, 92⟩,
  ⟨679, 676, 6, 10, 94⟩,
  ⟨679, 677, 6, 10, 92⟩,
  ⟨680, 8, 10, 6, 38⟩,
  ⟨680, 32, 10, 6, 38⟩,
  ⟨680, 40, 10, 8, 56⟩,
  ⟨680, 128, 8, 10, 40⟩,
  ⟨680, 136, 8, 10, 58⟩,
  ⟨680, 160, 8, 10, 58⟩,
  ⟨680, 168, 8, 10, 60⟩,
  ⟨680, 512, 8, 10, 40⟩,
  ⟨680, 520, 8, 10, 58⟩,
  ⟨680, 544, 8, 10, 58⟩,
  ⟨680, 552, 8, 10, 60⟩,
  ⟨680, 640, 6, 12, 52⟩,
  ⟨680, 648, 6, 12, 56⟩,
  ⟨680, 672, 6, 12, 56⟩,
  ⟨680, 680, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange679Keys : erdos1011PriceS10A6L7EdgeRange679Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange679Domain 679 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange679Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange679Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange679 {R J : Nat}
    (hR : 679 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange679Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange679Keys erdos1011PriceS10A6L7EdgeRange679Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange679
