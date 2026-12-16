import type {
  ActionDefinition,
  ActionMetadata,
  ActionParam,
  ActionReturnTypeForOptions,
  ApplyActionOptions,
  ApplyBatchActionOptions,
} from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';

export namespace checkAxiomConservativity {
  // Represents the definition of the parameters for the action
  export type ParamsDefinition = {
    axiomId: {
      displayName: 'AxiomId';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    axiomLabel: {
      displayName: 'AxiomLabel';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    canonicalTargetId: {
      displayName: 'CanonicalTargetId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    createdAt: {
      displayName: 'CreatedAt';
      multiplicity: false;
      nullable: false;
      type: 'timestamp';
    };
    egressPermitted: {
      displayName: 'EgressPermitted';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    executionMode: {
      displayName: 'ExecutionMode';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    governanceStatus: {
      displayName: 'GovernanceStatus';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    isConservative: {
      displayName: 'IsConservative';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    isFoundation: {
      displayName: 'IsFoundation';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    lastAuditDate: {
      displayName: 'LastAuditDate';
      multiplicity: false;
      nullable: true;
      type: 'timestamp';
    };
    ontologyVerificationState: {
      displayName: 'OntologyVerificationState';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    repositoryAnchorId: {
      displayName: 'RepositoryAnchorId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    statementHash: {
      displayName: 'StatementHash';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    updatedAt: {
      displayName: 'UpdatedAt';
      multiplicity: false;
      nullable: true;
      type: 'timestamp';
    };
    validationDigest: {
      displayName: 'ValidationDigest';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
  };

  /**
   * Validates that an axiom is scoped conservatively over the reference foundation (HF and Mathlib ZFSet models).
   */
  export interface Params {
    readonly axiomId: ActionParam.PrimitiveType<'string'>;

    readonly axiomLabel: ActionParam.PrimitiveType<'string'>;

    readonly canonicalTargetId?: ActionParam.PrimitiveType<'string'> | null;

    readonly createdAt: ActionParam.PrimitiveType<'timestamp'>;

    readonly egressPermitted: ActionParam.PrimitiveType<'boolean'>;

    readonly executionMode: ActionParam.PrimitiveType<'string'>;

    readonly governanceStatus: ActionParam.PrimitiveType<'string'>;

    readonly isConservative: ActionParam.PrimitiveType<'boolean'>;

    readonly isFoundation: ActionParam.PrimitiveType<'boolean'>;

    readonly lastAuditDate?: ActionParam.PrimitiveType<'timestamp'> | null;

    readonly ontologyVerificationState?: ActionParam.PrimitiveType<'string'> | null;

    readonly repositoryAnchorId?: ActionParam.PrimitiveType<'string'> | null;

    readonly statementHash?: ActionParam.PrimitiveType<'string'> | null;

    readonly updatedAt?: ActionParam.PrimitiveType<'timestamp'> | null;

    readonly validationDigest: ActionParam.PrimitiveType<'string'>;
  }

  // Represents a fqn of the action
  export interface Signatures {
    /**
     * Validates that an axiom is scoped conservatively over the reference foundation (HF and Mathlib ZFSet models).
     */
    applyAction<OP extends ApplyActionOptions>(
      args: checkAxiomConservativity.Params,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;

    batchApplyAction<OP extends ApplyBatchActionOptions>(
      args: ReadonlyArray<checkAxiomConservativity.Params>,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;
  }
}

/**
 * Validates that an axiom is scoped conservatively over the reference foundation (HF and Mathlib ZFSet models).
 *
 * **Note on null values:** _For optional parameters, explicitly providing a null value instead of undefined
 * can change the behavior of the applied action. If prefills are configured, null prevents them
 * from being applied. If a parameter modifies an object's property, null will clear the data from
 * the object, whereas undefined would not modify that property._
 * @param {ActionParam.PrimitiveType<"string">} axiomId
 * @param {ActionParam.PrimitiveType<"string">} axiomLabel
 * @param {ActionParam.PrimitiveType<"string">} [canonicalTargetId]
 * @param {ActionParam.PrimitiveType<"timestamp">} createdAt
 * @param {ActionParam.PrimitiveType<"boolean">} egressPermitted
 * @param {ActionParam.PrimitiveType<"string">} executionMode
 * @param {ActionParam.PrimitiveType<"string">} governanceStatus
 * @param {ActionParam.PrimitiveType<"boolean">} isConservative
 * @param {ActionParam.PrimitiveType<"boolean">} isFoundation
 * @param {ActionParam.PrimitiveType<"timestamp">} [lastAuditDate]
 * @param {ActionParam.PrimitiveType<"string">} [ontologyVerificationState]
 * @param {ActionParam.PrimitiveType<"string">} [repositoryAnchorId]
 * @param {ActionParam.PrimitiveType<"string">} [statementHash]
 * @param {ActionParam.PrimitiveType<"timestamp">} [updatedAt]
 * @param {ActionParam.PrimitiveType<"string">} validationDigest
 */
export interface checkAxiomConservativity extends ActionDefinition<checkAxiomConservativity.Signatures> {
  __DefinitionMetadata?: {
    apiName: 'checkAxiomConservativity';
    description: 'Validates that an axiom is scoped conservatively over the reference foundation (HF and Mathlib ZFSet models).';
    displayName: 'Check Axiom Conservativity';
    modifiedEntities: {
      AxiomDeclaration: {
        created: true;
        modified: false;
      };
    };
    parameters: checkAxiomConservativity.ParamsDefinition;
    rid: 'ri.action.check-axiom-conservativity';
    status: 'ACTIVE';
    type: 'action';
    unsanitizedApiName: 'check-axiom-conservativity';

    signatures: checkAxiomConservativity.Signatures;
  };
  apiName: 'checkAxiomConservativity';
  type: 'action';
  unsanitizedApiName: 'check-axiom-conservativity';
  osdkMetadata: typeof $osdkMetadata;
}

export const checkAxiomConservativity: checkAxiomConservativity = {
  apiName: 'checkAxiomConservativity',
  type: 'action',
  unsanitizedApiName: 'check-axiom-conservativity',
  osdkMetadata: $osdkMetadata,
};
