import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange745Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange745Table : List Erdos1011PriceWitness := [
  ⟨745, 1, 8, 6, 48⟩,
  ⟨745, 8, 8, 4, 46⟩,
  ⟨745, 9, 6, 6, 74⟩,
  ⟨745, 32, 8, 6, 46⟩,
  ⟨745, 33, 6, 6, 76⟩,
  ⟨745, 40, 6, 6, 76⟩,
  ⟨745, 41, 6, 8, 90⟩,
  ⟨745, 64, 6, 8, 48⟩,
  ⟨745, 72, 6, 8, 74⟩,
  ⟨745, 128, 6, 8, 48⟩,
  ⟨745, 129, 6, 8, 74⟩,
  ⟨745, 136, 6, 8, 74⟩,
  ⟨745, 137, 6, 8, 88⟩,
  ⟨745, 160, 6, 8, 74⟩,
  ⟨745, 161, 6, 8, 90⟩,
  ⟨745, 168, 6, 8, 90⟩,
  ⟨745, 169, 6, 8, 96⟩,
  ⟨745, 192, 6, 8, 74⟩,
  ⟨745, 200, 6, 8, 90⟩,
  ⟨745, 512, 6, 8, 48⟩,
  ⟨745, 513, 6, 8, 74⟩,
  ⟨745, 520, 6, 8, 74⟩,
  ⟨745, 521, 6, 8, 88⟩,
  ⟨745, 544, 6, 8, 74⟩,
  ⟨745, 545, 6, 8, 90⟩,
  ⟨745, 552, 6, 8, 90⟩,
  ⟨745, 553, 6, 8, 96⟩,
  ⟨745, 576, 6, 8, 74⟩,
  ⟨745, 584, 6, 8, 90⟩,
  ⟨745, 640, 6, 8, 74⟩,
  ⟨745, 641, 6, 10, 90⟩,
  ⟨745, 648, 6, 8, 90⟩,
  ⟨745, 649, 6, 10, 94⟩,
  ⟨745, 672, 6, 10, 90⟩,
  ⟨745, 673, 4, 10, 96⟩,
  ⟨745, 680, 6, 10, 96⟩,
  ⟨745, 681, 6, 10, 92⟩,
  ⟨745, 704, 4, 10, 86⟩,
  ⟨745, 712, 4, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange745Keys : erdos1011PriceS10A6L7EdgeRange745Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange745Domain 745 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange745Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange745Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange745 {R J : Nat}
    (hR : 745 ≤ R ∧ R < 746) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange745Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange745Keys erdos1011PriceS10A6L7EdgeRange745Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange745
