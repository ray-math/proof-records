import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange443Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange443Table : List Erdos1011PriceWitness := [
  ⟨443, 1, 6, 4, 48⟩,
  ⟨443, 2, 6, 4, 48⟩,
  ⟨443, 8, 6, 4, 48⟩,
  ⟨443, 9, 6, 6, 78⟩,
  ⟨443, 10, 6, 6, 80⟩,
  ⟨443, 16, 6, 6, 48⟩,
  ⟨443, 17, 6, 6, 80⟩,
  ⟨443, 18, 6, 6, 80⟩,
  ⟨443, 32, 6, 4, 48⟩,
  ⟨443, 33, 6, 6, 80⟩,
  ⟨443, 34, 6, 6, 78⟩,
  ⟨443, 40, 6, 6, 78⟩,
  ⟨443, 41, 6, 6, 100⟩,
  ⟨443, 42, 6, 6, 100⟩,
  ⟨443, 128, 6, 6, 48⟩,
  ⟨443, 129, 6, 6, 80⟩,
  ⟨443, 130, 6, 6, 80⟩,
  ⟨443, 136, 6, 6, 80⟩,
  ⟨443, 137, 4, 8, 98⟩,
  ⟨443, 138, 4, 8, 100⟩,
  ⟨443, 144, 4, 8, 76⟩,
  ⟨443, 145, 4, 8, 92⟩,
  ⟨443, 146, 4, 8, 92⟩,
  ⟨443, 160, 6, 6, 80⟩,
  ⟨443, 161, 4, 8, 100⟩,
  ⟨443, 162, 4, 8, 98⟩,
  ⟨443, 168, 4, 8, 98⟩,
  ⟨443, 169, 4, 8, 108⟩,
  ⟨443, 170, 4, 8, 108⟩,
  ⟨443, 256, 6, 6, 48⟩,
  ⟨443, 257, 6, 6, 80⟩,
  ⟨443, 258, 6, 6, 80⟩,
  ⟨443, 264, 6, 6, 80⟩,
  ⟨443, 265, 4, 8, 98⟩,
  ⟨443, 266, 4, 8, 100⟩,
  ⟨443, 272, 4, 8, 76⟩,
  ⟨443, 273, 4, 8, 92⟩,
  ⟨443, 274, 4, 8, 92⟩,
  ⟨443, 288, 6, 6, 80⟩,
  ⟨443, 289, 4, 8, 100⟩,
  ⟨443, 290, 4, 8, 98⟩,
  ⟨443, 296, 4, 8, 98⟩,
  ⟨443, 297, 4, 8, 108⟩,
  ⟨443, 298, 4, 8, 108⟩,
  ⟨443, 384, 4, 8, 76⟩,
  ⟨443, 385, 4, 8, 92⟩,
  ⟨443, 386, 4, 8, 92⟩,
  ⟨443, 392, 4, 8, 92⟩,
  ⟨443, 393, 4, 8, 102⟩,
  ⟨443, 394, 4, 10, 104⟩,
  ⟨443, 400, 4, 10, 88⟩,
  ⟨443, 401, 3, 10, 97⟩,
  ⟨443, 402, 3, 10, 97⟩,
  ⟨443, 416, 4, 8, 92⟩,
  ⟨443, 417, 4, 10, 104⟩,
  ⟨443, 418, 4, 8, 102⟩,
  ⟨443, 424, 4, 8, 102⟩,
  ⟨443, 425, 4, 10, 106⟩,
  ⟨443, 426, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange443Keys : erdos1011PriceS10A6L7EdgeRange443Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange443Domain 443 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange443Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange443Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange443 {R J : Nat}
    (hR : 443 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange443Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange443Keys erdos1011PriceS10A6L7EdgeRange443Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange443
