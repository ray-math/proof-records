import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range423Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range423Table : List Erdos1011PriceWitness := [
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
  ⟨423, 130, 6, 8, 70⟩,
  ⟨423, 132, 6, 8, 72⟩,
  ⟨423, 133, 6, 8, 86⟩,
  ⟨423, 160, 6, 8, 74⟩,
  ⟨423, 161, 6, 8, 88⟩,
  ⟨423, 162, 6, 8, 84⟩,
  ⟨423, 164, 6, 8, 86⟩,
  ⟨423, 165, 6, 8, 88⟩,
  ⟨423, 256, 6, 8, 48⟩,
  ⟨423, 257, 6, 8, 74⟩,
  ⟨423, 258, 6, 8, 70⟩,
  ⟨423, 260, 6, 8, 72⟩,
  ⟨423, 261, 6, 8, 86⟩,
  ⟨423, 288, 6, 8, 74⟩,
  ⟨423, 289, 6, 8, 88⟩,
  ⟨423, 290, 6, 8, 84⟩,
  ⟨423, 292, 6, 8, 86⟩,
  ⟨423, 293, 6, 8, 88⟩,
  ⟨423, 384, 6, 8, 70⟩,
  ⟨423, 385, 6, 8, 84⟩,
  ⟨423, 386, 4, 8, 76⟩,
  ⟨423, 388, 6, 8, 82⟩,
  ⟨423, 389, 4, 8, 84⟩,
  ⟨423, 416, 6, 8, 84⟩,
  ⟨423, 417, 6, 8, 86⟩,
  ⟨423, 418, 4, 8, 78⟩,
  ⟨423, 420, 6, 8, 84⟩,
  ⟨424, 8, 8, 6, 32⟩,
  ⟨424, 32, 8, 6, 32⟩,
  ⟨424, 40, 8, 8, 48⟩,
  ⟨424, 128, 8, 8, 32⟩,
  ⟨424, 136, 8, 8, 48⟩,
  ⟨424, 160, 8, 8, 48⟩,
  ⟨424, 168, 8, 8, 48⟩,
  ⟨424, 256, 8, 8, 32⟩,
  ⟨424, 264, 8, 8, 48⟩,
  ⟨424, 288, 8, 8, 48⟩,
  ⟨424, 296, 8, 8, 48⟩,
  ⟨424, 384, 6, 8, 44⟩,
  ⟨424, 392, 6, 8, 44⟩,
  ⟨424, 416, 6, 8, 44⟩,
  ⟨424, 424, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range423Keys : erdos1011PriceS10A4L7Range423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range423Domain 423 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range423Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 425) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range423Keys erdos1011PriceS10A4L7Range423Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range423
