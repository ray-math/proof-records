import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange683Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange683Table : List Erdos1011PriceWitness := [
  ⟨683, 1, 8, 6, 52⟩,
  ⟨683, 2, 8, 6, 52⟩,
  ⟨683, 8, 8, 4, 50⟩,
  ⟨683, 9, 8, 6, 82⟩,
  ⟨683, 10, 8, 6, 84⟩,
  ⟨683, 32, 8, 4, 50⟩,
  ⟨683, 33, 8, 6, 84⟩,
  ⟨683, 34, 8, 6, 82⟩,
  ⟨683, 40, 8, 6, 80⟩,
  ⟨683, 41, 8, 6, 100⟩,
  ⟨683, 42, 8, 6, 100⟩,
  ⟨683, 128, 8, 8, 52⟩,
  ⟨683, 129, 6, 8, 82⟩,
  ⟨683, 130, 6, 8, 82⟩,
  ⟨683, 136, 6, 8, 82⟩,
  ⟨683, 137, 6, 8, 96⟩,
  ⟨683, 138, 6, 8, 98⟩,
  ⟨683, 160, 6, 8, 82⟩,
  ⟨683, 161, 6, 8, 98⟩,
  ⟨683, 162, 6, 8, 96⟩,
  ⟨683, 168, 6, 8, 96⟩,
  ⟨683, 169, 6, 8, 102⟩,
  ⟨683, 170, 6, 8, 102⟩,
  ⟨683, 512, 8, 8, 52⟩,
  ⟨683, 513, 6, 8, 82⟩,
  ⟨683, 514, 6, 8, 82⟩,
  ⟨683, 520, 6, 8, 82⟩,
  ⟨683, 521, 6, 8, 96⟩,
  ⟨683, 522, 6, 8, 98⟩,
  ⟨683, 544, 6, 8, 82⟩,
  ⟨683, 545, 6, 8, 98⟩,
  ⟨683, 546, 6, 8, 96⟩,
  ⟨683, 552, 6, 8, 96⟩,
  ⟨683, 553, 6, 8, 102⟩,
  ⟨683, 554, 6, 8, 102⟩,
  ⟨683, 640, 6, 10, 74⟩,
  ⟨683, 641, 4, 10, 84⟩,
  ⟨683, 642, 4, 10, 84⟩,
  ⟨683, 648, 4, 10, 90⟩,
  ⟨683, 649, 4, 10, 88⟩,
  ⟨683, 650, 4, 10, 90⟩,
  ⟨683, 672, 4, 10, 90⟩,
  ⟨683, 673, 4, 10, 90⟩,
  ⟨683, 674, 4, 10, 88⟩,
  ⟨683, 680, 4, 10, 94⟩,
  ⟨683, 681, 4, 10, 88⟩,
  ⟨683, 682, 4, 10, 88⟩,
  ⟨684, 4, 8, 8, 44⟩,
  ⟨684, 8, 8, 6, 44⟩,
  ⟨684, 32, 8, 6, 42⟩,
  ⟨684, 36, 8, 8, 68⟩,
  ⟨684, 40, 8, 8, 68⟩,
  ⟨684, 128, 8, 8, 44⟩,
  ⟨684, 132, 8, 10, 70⟩,
  ⟨684, 136, 8, 8, 70⟩,
  ⟨684, 160, 8, 8, 68⟩,
  ⟨684, 164, 8, 10, 80⟩,
  ⟨684, 168, 8, 10, 80⟩,
  ⟨684, 512, 8, 8, 44⟩,
  ⟨684, 516, 8, 10, 70⟩,
  ⟨684, 520, 8, 8, 70⟩,
  ⟨684, 544, 8, 8, 68⟩,
  ⟨684, 548, 8, 10, 80⟩,
  ⟨684, 552, 8, 10, 80⟩,
  ⟨684, 640, 6, 10, 64⟩,
  ⟨684, 644, 6, 10, 74⟩,
  ⟨684, 648, 6, 10, 74⟩,
  ⟨684, 672, 6, 10, 74⟩,
  ⟨684, 676, 6, 10, 74⟩,
  ⟨684, 680, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange683Keys : erdos1011PriceS10A6L7EdgeRange683Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange683Domain 683 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange683Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange683Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange683 {R J : Nat}
    (hR : 683 ≤ R ∧ R < 685) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange683Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange683Keys erdos1011PriceS10A6L7EdgeRange683Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange683
