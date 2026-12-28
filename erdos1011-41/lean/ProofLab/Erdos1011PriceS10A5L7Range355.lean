import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range355Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range355Table : List Erdos1011PriceWitness := [
  ⟨355, 1, 8, 8, 46⟩,
  ⟨355, 2, 8, 8, 46⟩,
  ⟨355, 32, 8, 8, 46⟩,
  ⟨355, 33, 8, 10, 72⟩,
  ⟨355, 34, 8, 8, 72⟩,
  ⟨355, 64, 8, 8, 46⟩,
  ⟨355, 66, 8, 10, 72⟩,
  ⟨355, 256, 8, 8, 46⟩,
  ⟨355, 257, 8, 10, 70⟩,
  ⟨355, 258, 8, 10, 72⟩,
  ⟨355, 288, 8, 10, 72⟩,
  ⟨355, 289, 8, 10, 80⟩,
  ⟨355, 290, 8, 10, 82⟩,
  ⟨355, 320, 8, 10, 70⟩,
  ⟨355, 322, 8, 10, 80⟩,
  ⟨356, 4, 10, 8, 40⟩,
  ⟨356, 32, 10, 10, 40⟩,
  ⟨356, 36, 10, 10, 60⟩,
  ⟨356, 64, 10, 10, 40⟩,
  ⟨356, 68, 10, 10, 60⟩,
  ⟨356, 256, 10, 10, 40⟩,
  ⟨356, 260, 8, 10, 60⟩,
  ⟨356, 288, 8, 10, 58⟩,
  ⟨356, 292, 8, 10, 58⟩,
  ⟨356, 320, 8, 10, 58⟩,
  ⟨356, 324, 8, 10, 58⟩,
  ⟨357, 1, 10, 8, 48⟩,
  ⟨357, 4, 10, 6, 48⟩,
  ⟨357, 5, 8, 8, 76⟩,
  ⟨357, 32, 8, 8, 50⟩,
  ⟨357, 33, 8, 8, 76⟩,
  ⟨357, 36, 8, 8, 74⟩,
  ⟨357, 37, 8, 10, 86⟩,
  ⟨357, 64, 8, 10, 48⟩,
  ⟨357, 68, 8, 10, 74⟩,
  ⟨357, 256, 8, 10, 48⟩,
  ⟨357, 257, 8, 10, 74⟩,
  ⟨357, 260, 8, 10, 74⟩,
  ⟨357, 261, 8, 10, 84⟩,
  ⟨357, 288, 8, 10, 72⟩,
  ⟨357, 289, 8, 10, 82⟩,
  ⟨357, 292, 8, 10, 82⟩,
  ⟨357, 293, 8, 10, 76⟩,
  ⟨357, 320, 8, 10, 70⟩,
  ⟨357, 324, 8, 10, 80⟩,
  ⟨358, 2, 8, 8, 48⟩,
  ⟨358, 4, 8, 8, 48⟩,
  ⟨358, 32, 8, 8, 48⟩,
  ⟨358, 34, 8, 8, 74⟩,
  ⟨358, 36, 8, 10, 72⟩,
  ⟨358, 64, 8, 8, 48⟩,
  ⟨358, 66, 8, 8, 76⟩,
  ⟨358, 68, 8, 8, 74⟩,
  ⟨358, 256, 8, 10, 46⟩,
  ⟨358, 258, 8, 10, 72⟩,
  ⟨358, 260, 8, 10, 70⟩,
  ⟨358, 288, 8, 10, 70⟩,
  ⟨358, 290, 8, 10, 80⟩,
  ⟨358, 292, 6, 10, 74⟩,
  ⟨358, 320, 8, 10, 72⟩,
  ⟨358, 322, 8, 10, 82⟩,
  ⟨358, 324, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range355Keys : erdos1011PriceS10A5L7Range355Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range355Domain 355 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range355Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range355Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range355 {R J : Nat}
    (hR : 355 ≤ R ∧ R < 359) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range355Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range355Keys erdos1011PriceS10A5L7Range355Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range355
