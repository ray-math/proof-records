import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange423Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange423Table : List Erdos1011PriceWitness := [
  ⟨423, 1, 8, 6, 46⟩,
  ⟨423, 2, 6, 8, 48⟩,
  ⟨423, 4, 8, 6, 48⟩,
  ⟨423, 5, 6, 6, 76⟩,
  ⟨423, 32, 8, 4, 46⟩,
  ⟨423, 33, 6, 6, 76⟩,
  ⟨423, 34, 6, 8, 74⟩,
  ⟨423, 36, 6, 6, 74⟩,
  ⟨423, 37, 6, 8, 90⟩,
  ⟨423, 128, 6, 8, 48⟩,
  ⟨423, 129, 6, 8, 74⟩,
  ⟨423, 130, 6, 8, 74⟩,
  ⟨423, 132, 6, 8, 74⟩,
  ⟨423, 133, 6, 8, 90⟩,
  ⟨423, 160, 6, 8, 74⟩,
  ⟨423, 161, 6, 8, 90⟩,
  ⟨423, 162, 6, 8, 90⟩,
  ⟨423, 164, 6, 8, 88⟩,
  ⟨423, 165, 6, 8, 96⟩,
  ⟨423, 256, 6, 8, 48⟩,
  ⟨423, 257, 6, 8, 74⟩,
  ⟨423, 258, 6, 8, 74⟩,
  ⟨423, 260, 6, 8, 74⟩,
  ⟨423, 261, 6, 8, 90⟩,
  ⟨423, 288, 6, 8, 74⟩,
  ⟨423, 289, 6, 8, 90⟩,
  ⟨423, 290, 6, 8, 90⟩,
  ⟨423, 292, 6, 8, 88⟩,
  ⟨423, 293, 6, 8, 96⟩,
  ⟨423, 384, 6, 8, 74⟩,
  ⟨423, 385, 6, 10, 90⟩,
  ⟨423, 386, 4, 10, 86⟩,
  ⟨423, 388, 6, 10, 90⟩,
  ⟨423, 389, 4, 10, 96⟩,
  ⟨423, 416, 6, 8, 90⟩,
  ⟨423, 417, 6, 10, 96⟩,
  ⟨423, 418, 4, 10, 92⟩,
  ⟨423, 420, 6, 10, 94⟩,
  ⟨423, 421, 6, 10, 92⟩,
  ⟨424, 8, 10, 6, 38⟩,
  ⟨424, 32, 10, 6, 38⟩,
  ⟨424, 40, 10, 8, 56⟩,
  ⟨424, 128, 8, 10, 40⟩,
  ⟨424, 136, 8, 10, 58⟩,
  ⟨424, 160, 8, 10, 58⟩,
  ⟨424, 168, 8, 10, 60⟩,
  ⟨424, 256, 8, 10, 40⟩,
  ⟨424, 264, 8, 10, 58⟩,
  ⟨424, 288, 8, 10, 58⟩,
  ⟨424, 296, 8, 10, 60⟩,
  ⟨424, 384, 6, 12, 52⟩,
  ⟨424, 392, 6, 12, 56⟩,
  ⟨424, 416, 6, 12, 56⟩,
  ⟨424, 424, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange423Keys : erdos1011PriceS10A6L7EdgeRange423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange423Domain 423 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange423Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 425) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange423Keys erdos1011PriceS10A6L7EdgeRange423Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange423
